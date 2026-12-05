module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sota Miyazawa, Taichiro Takagi, "Novel
   energy preserving bijections between affine crystals for $U_q(\widehat{\mathfrak{sl}}_2)$ and
   integer partitions", arXiv:2605.30806 (v1), https://arxiv.org/abs/2605.30806. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2605_30806.BlockRemovalConfluence
public import Papers.arxiv_2605_30806.BranchingSeries

/-!
# Inverse Bijections, Energy Preservation, and Section 1 Verifications

Formalizes §1, §6, §7.1, and §7.2 of Miyazawa–Takagi (arXiv:2605.30806v1):
1. Inversion of the $\tilde{e}_1$-raising and Frobenius bit-string correspondence
   (`highestWordEquivBoundedDiag`, `wordEps1_frobeniusBitEquiv`), together with `decodePath`,
   `partitionEquivF1Highest`, `decodePath_encodePath`, and `encodePath_decodePath`.
2. The main bijections `psqEquivPSet`, `preEquivPSet`, `psqEquivCSet`, `preEquivCSet`, and
   `partitionEquivPWeightSet` preserving left energy $E_\gets^{\Lambda_a}$ and representation
   dimensions $2r+1$ and $2r'+2$.
3. Section 1 branching-function exponent, partial product, and infinite Euler-product power series
   identities (`branchingExponent_zero`, `branchingExponent_one`, `branchingPartialProduct_zero`,
   `branchingPartialProduct_one`, `branchingSeries_zero_eq`, `branchingSeries_one_eq`) and
   verification of the five degree-4 crystal components in $B(\Lambda_0)$
   (`witness_degree4_components`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_30806

open YoungDiagram Finset TauCeti NormalCrystal
open scoped BigOperators PowerSeries PowerSeries.WithPiTopology

/-! ### 1. Inverting Crystal Raising, `01 ↦ 0011`, and Block Insertion -/

private lemma count_true_and_false_of_wordF1_eq_some {w w' : List Bool}
    (h : wordF1 w = some w') :
    w'.count true = w.count true + 1 ∧ w.count false = w'.count false + 1 := by
  induction w generalizing w' with
  | nil => simp at h
  | cons x u ih => cases x with
    | true =>
      rw [wordF1_cons_true, Option.map_eq_some_iff] at h
      obtain ⟨u', hu', rfl⟩ := h
      obtain ⟨ihT, ihF⟩ := ih hu'
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
      omega
    | false =>
      rw [wordF1_cons_false] at h
      split_ifs at h with hε
      · obtain rfl := Option.some.inj h
        simp
      · obtain ⟨u', hu', rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨ihT, ihF⟩ := ih hu'
        simp
        omega

private lemma count_true_and_false_of_fIter_eq_some :
    ∀ {n : ℕ} {w w' : List Bool},
      typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode n w = some w' →
      w'.count true = w.count true + n ∧ w.count false = w'.count false + n
  | 0, w, w', h => by
    rw [fIter_zero, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  | n + 1, w, w', h => by
    rw [fIter_succ, Option.bind_eq_some_iff] at h
    obtain ⟨u, hu, hu'⟩ := h
    obtain ⟨hT1, hF1⟩ := count_true_and_false_of_wordF1_eq_some (wordF1_def w ▸ hu)
    obtain ⟨hT2, hF2⟩ := count_true_and_false_of_fIter_eq_some hu'
    omega

private lemma fIter_exists_of_highest {a : Fin 2} {d : ℕ} {w : List Bool}
    (hw_high : wordIsF1Highest w) (hw_len : w.length = 2 * d + a.val) :
    ∃ (r : ℕ) (w' : List Bool),
      wordPhi1 w = 2 * r + a.val ∧
      typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode r w = some w' ∧
      wordE1Iter r w' = some w ∧
      wordEps1 w' = r ∧
      wordPhi1 w' = r + a.val ∧
      w'.count true = d ∧
      w'.count false = d + a.val := by
  have hε : wordEps1 w = 0 := (wordIsF1Highest_iff_wordEps1_eq_zero w).mp hw_high
  have hsub := wordPhi1_sub_wordEps1 w
  have hcnt := count_true_add_count_false w
  have hphi_eq : 2 * w.count true + wordPhi1 w = 2 * d + a.val := by omega
  set r := (wordPhi1 w - a.val) / 2
  have hr_phi : wordPhi1 w = 2 * r + a.val := by omega
  have hr_le : r ≤ typeAOneStdCrystal.wordCrystal.φ sl2SimpleNode w := by
    rw [← wordPhi1_def]; omega
  obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp
    ((typeAOneStdCrystal.wordCrystal.isSome_fIter_iff).mpr hr_le)
  have he' : wordE1Iter r w' = some w := by
    rw [wordE1Iter_eq_eIter]
    exact (typeAOneStdCrystal.wordCrystal.fIter_eq_some_iff).mp hw'
  have hε' : wordEps1 w' = r := by
    have := typeAOneStdCrystal.wordCrystal.ε_of_fIter_eq_some hw'
    rw [← wordEps1_def, ← wordEps1_def, hε, zero_add] at this
    exact this
  have hφ' : wordPhi1 w' = r + a.val := by
    have := typeAOneStdCrystal.wordCrystal.φ_of_fIter_eq_some hw'
    rw [← wordPhi1_def, ← wordPhi1_def, hr_phi] at this
    omega
  obtain ⟨hT, hF⟩ := count_true_and_false_of_fIter_eq_some hw'
  refine ⟨r, w', hr_phi, hw', he', hε', hφ', ?_, ?_⟩
  · omega
  · have hlen' : w'.length = 2 * d + a.val := by
      have := length_of_wordE1Iter_eq_some he'; omega
    have hcnt' := count_true_add_count_false w'
    omega

private lemma highest_of_balanced {a : Fin 2} {d : ℕ} (p' : BalancedWord d (d + a.val)) :
    ∃ (r : ℕ) (w : List Bool),
      r = wordEps1 p'.1 ∧
      wordPhi1 p'.1 = r + a.val ∧
      wordE1Iter r p'.1 = some w ∧
      wordIsF1Highest w ∧
      w.length = 2 * d + a.val ∧
      wordPhi1 w = 2 * r + a.val ∧
      typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode r w = some p'.1 := by
  set r := wordEps1 p'.1
  have hφ : wordPhi1 p'.1 = r + a.val :=
    wordPhi1_eq_wordEps1_add_of_balanced p'.2.1 p'.2.2
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (isSome_wordE1Iter_iff.mpr (le_refl r))
  have hεw : wordEps1 w = 0 := by
    have := wordEps1_of_wordE1Iter_eq_some hw; omega
  have hhigh : wordIsF1Highest w := (wordIsF1Highest_iff_wordEps1_eq_zero w).mpr hεw
  have hlen : w.length = 2 * d + a.val := by
    have := length_of_wordE1Iter_eq_some hw
    have hbal := balancedWord_length p'
    omega
  have hφw : wordPhi1 w = 2 * r + a.val := by
    have := wordPhi1_of_wordE1Iter_eq_some hw; omega
  have hf : typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode r w = some p'.1 :=
    (typeAOneStdCrystal.wordCrystal.fIter_eq_some_iff).mpr (wordE1Iter_eq_eIter r p'.1 ▸ hw)
  exact ⟨r, w, rfl, hφ, hw, hhigh, hlen, hφw, hf⟩

private lemma option_get_eq_of_eq_some {α : Type*} {o : Option α} {h : o.isSome} {x : α}
    (hx : o = some x) : o.get h = x := by
  subst hx; rfl

/-- Equivalence between `f̃₁`-highest bit words of length `2 * d + a` and Young diagrams inside a
`d × (d + a)` rectangle, combining `f̃₁^{f^(a)}` with `(frobeniusBitEquiv d (d + a)).symm`. -/
def highestWordEquivBoundedDiag (a : Fin 2) (d : ℕ) :
    {w : List Bool // wordIsF1Highest w ∧ w.length = 2 * d + a.val} ≃
      BoundedDiag d (d + a.val) where
  toFun w :=
    let r := (wordPhi1 w.1 - a.val) / 2
    let hle : r ≤ typeAOneStdCrystal.wordCrystal.φ sl2SimpleNode w.1 := by
      have hε := (wordIsF1Highest_iff_wordEps1_eq_zero w.1).mp w.2.1
      have hsub := wordPhi1_sub_wordEps1 w.1
      have hcnt := count_true_add_count_false w.1
      rw [← wordPhi1_def]
      omega
    let w' := (typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode r w.1).get
      ((typeAOneStdCrystal.wordCrystal.isSome_fIter_iff).mpr hle)
    have hw'_spec : typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode r w.1 = some w' :=
      (Option.some_get _).symm
    have hbal : w'.count true = d ∧ w'.count false = d + a.val := by
      obtain ⟨r₀, w₀, hr₀, hw₀, _, _, _, hT₀, hF₀⟩ := fIter_exists_of_highest w.2.1 w.2.2
      have hreq : r₀ = r := by omega
      subst hreq
      rw [hw₀, Option.some.injEq] at hw'_spec
      exact hw'_spec ▸ ⟨hT₀, hF₀⟩
    (frobeniusBitEquiv d (d + a.val)).symm ⟨w', hbal⟩
  invFun R :=
    let p' := frobeniusBitEquiv d (d + a.val) R
    let r := wordEps1 p'.1
    let w := (wordE1Iter r p'.1).get (isSome_wordE1Iter_iff.mpr (le_refl r))
    have hw_spec : wordE1Iter r p'.1 = some w := (Option.some_get _).symm
    have hw_prop : wordIsF1Highest w ∧ w.length = 2 * d + a.val := by
      obtain ⟨r₀, w₀, hr₀, _, hw₀, hhigh₀, hlen₀, _, _⟩ := highest_of_balanced p'
      have hreq : r₀ = r := hr₀
      subst hreq
      rw [hw₀, Option.some.injEq] at hw_spec
      exact hw_spec ▸ ⟨hhigh₀, hlen₀⟩
    ⟨w, hw_prop⟩
  left_inv w := by
    ext1
    dsimp only
    set r := (wordPhi1 w.1 - a.val) / 2
    have hle : r ≤ typeAOneStdCrystal.wordCrystal.φ sl2SimpleNode w.1 := by
      have hε := (wordIsF1Highest_iff_wordEps1_eq_zero w.1).mp w.2.1
      have hsub := wordPhi1_sub_wordEps1 w.1
      have hcnt := count_true_add_count_false w.1
      rw [← wordPhi1_def]
      omega
    set w' := (typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode r w.1).get
      ((typeAOneStdCrystal.wordCrystal.isSome_fIter_iff).mpr hle)
    have hw' : typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode r w.1 = some w' :=
      (Option.some_get _).symm
    have hεw : wordEps1 w.1 = 0 := (wordIsF1Highest_iff_wordEps1_eq_zero w.1).mp w.2.1
    have hbal : w'.count true = d ∧ w'.count false = d + a.val := by
      obtain ⟨r₀, w₀, hr₀, hw₀, _, _, _, hT₀, hF₀⟩ := fIter_exists_of_highest w.2.1 w.2.2
      have hreq : r₀ = r := by omega
      subst hreq
      rw [hw₀, Option.some.injEq] at hw'
      exact hw' ▸ ⟨hT₀, hF₀⟩
    have hp'_eq : ((frobeniusBitEquiv d (d + a.val))
        ((frobeniusBitEquiv d (d + a.val)).symm ⟨w', hbal⟩)).1 = w' :=
      congrArg Subtype.val ((frobeniusBitEquiv d (d + a.val)).apply_symm_apply ⟨w', hbal⟩)
    have hε' : wordEps1 w' = r := by
      have := typeAOneStdCrystal.wordCrystal.ε_of_fIter_eq_some hw'
      rw [← wordEps1_def, ← wordEps1_def, hεw, zero_add] at this
      exact this
    have he' : wordE1Iter r w' = some w.1 := by
      rw [wordE1Iter_eq_eIter]
      exact (typeAOneStdCrystal.wordCrystal.fIter_eq_some_iff).mp hw'
    refine option_get_eq_of_eq_some ?_
    rw [hp'_eq, hε']
    exact he'
  right_inv R := by
    apply (frobeniusBitEquiv d (d + a.val)).injective
    rw [(frobeniusBitEquiv d (d + a.val)).apply_symm_apply]
    ext1
    dsimp only
    set p' := frobeniusBitEquiv d (d + a.val) R
    set r := wordEps1 p'.1
    set w := (wordE1Iter r p'.1).get (isSome_wordE1Iter_iff.mpr (le_refl r))
    have hw : wordE1Iter r p'.1 = some w := (Option.some_get _).symm
    have hφw : wordPhi1 w = 2 * r + a.val := by
      have h1 := wordPhi1_of_wordE1Iter_eq_some hw
      have h2 := wordPhi1_eq_wordEps1_add_of_balanced p'.2.1 p'.2.2
      omega
    have hr_eq : (wordPhi1 w - a.val) / 2 = r := by omega
    have hf : typeAOneStdCrystal.wordCrystal.fIter sl2SimpleNode r w = some p'.1 :=
      (typeAOneStdCrystal.wordCrystal.fIter_eq_some_iff).mpr (wordE1Iter_eq_eIter r p'.1 ▸ hw)
    refine option_get_eq_of_eq_some ?_
    rw [hr_eq]
    exact hf

private lemma highestWordEquivBoundedDiag_symm_pPrime {a : Fin 2} (μ : YoungDiagram) :
    ((highestWordEquivBoundedDiag a (durfeeRect a μ)).symm
      ⟨residualDiag a μ, residualDiag_colLen_le a μ, residualDiag_rowLen_le a μ⟩).1 =
      pRWord a μ := by
  dsimp [highestWordEquivBoundedDiag]
  have hp' : ((frobeniusBitEquiv (durfeeRect a μ) (durfeeRect a μ + a.val))
      ⟨residualDiag a μ, residualDiag_colLen_le a μ, residualDiag_rowLen_le a μ⟩).1 =
      pPrimeRWord a μ := by
    rw [frobeniusBitEquiv_apply, pPrimeRWord_def]
  refine option_get_eq_of_eq_some ?_
  rw [hp', wordEps1_pPrimeRWord]
  exact wordE1Iter_fStat_pPrimeRWord a μ

theorem wordEps1_frobeniusBitEquiv (a : Fin 2) (d : ℕ) (R : BoundedDiag d (d + a.val)) :
    wordEps1 (frobeniusBitEquiv d (d + a.val) R).1 = frobeniusRankGap d R.1 := by
  rw [frobeniusBitEquiv_apply]
  exact wordEps1_diagToBitString R.2.1 R.2.2

private lemma collapseDoubleZeroOne_length_mod_two {a : Fin 2} {w₀ : List Bool}
    (hc₀ : IsCanonWord a w₀) (hz₀ : ZeroZeroOneOneProp w₀) :
    (collapseDoubleZeroOne w₀).length =
      2 * ((collapseDoubleZeroOne w₀).length / 2) + a.val ∧
    (collapseDoubleZeroOne w₀).length % 2 = a.val := by
  have hlen := length_doubleZeroOne (collapseDoubleZeroOne w₀)
  have hmod := length_doubleZeroOne_mod_two (collapseDoubleZeroOne w₀)
  rw [doubleZeroOne_collapseDoubleZeroOne hz₀] at hlen hmod
  have hw₀ := ((isCanonWord_iff a w₀).mp hc₀).1
  omega

private lemma f1HighestCanonWordEquiv_wordIsF1Highest {a : Fin 2} {w : List Bool}
    (hc : IsCanonWord a w) (hhigh : wordIsF1Highest w) :
    wordIsF1Highest (collapseDoubleZeroOne (removeRemovableBlocks a w)) := by
  have hz₀ : ZeroZeroOneOneProp (removeRemovableBlocks a w) :=
    zeroZeroOneOneProp_removeRemovableBlocks hc
  rw [wordIsF1Highest_iff_wordEps1_eq_zero, ← wordEps1_doubleZeroOne,
    doubleZeroOne_collapseDoubleZeroOne hz₀,
    wordEps1_eq_of_reduceZeroOne_eq (reduceZeroOne_removeRemovableBlocks a w)]
  exact (wordIsF1Highest_iff_wordEps1_eq_zero w).mp hhigh

private lemma exists_canon_mult_of_canon {a : Fin 2} {w : List Bool} (hc : IsCanonWord a w) :
    ∃ mult : List ℕ,
      mult.length = (spotsOfWord a (removeRemovableBlocks a w)).length ∧
      w = insertSpots a (removeRemovableBlocks a w) mult := by
  obtain ⟨w₀, mult, hc₀, hz₀, hm, hw⟩ := insertSpots_surj_on_canon w.length le_rfl hc
  have hw₀ : removeRemovableBlocks a w = w₀ := by
    rw [hw]
    exact removeRemovableBlocks_eq_of_insertSpots hc₀ hz₀ hm
  exact ⟨mult, hw₀ ▸ hm, hw₀ ▸ hw⟩

private lemma f1HighestCanonWordEquiv_toFun_eq (a : Fin 2)
    (d : ℕ) (R : BoundedDiag d (d + a.val)) (Q : {Q : YoungDiagram // Q.rowLen 0 ≤ 2 * d + a.val})
    (w : List Bool) (hw : w =
      insertSpots a (doubleZeroOne ((highestWordEquivBoundedDiag a d).symm R).1)
      (multOfQ (2 * d + a.val) Q.1))
    (hc : IsCanonWord a w) (hhigh : wordIsF1Highest w) :
    let w₀ := removeRemovableBlocks a w
    let hc₀ : IsCanonWord a w₀ := isCanonWord_removeRemovableBlocks hc
    let hz₀ : ZeroZeroOneOneProp w₀ := zeroZeroOneOneProp_removeRemovableBlocks hc
    let wPR := collapseDoubleZeroOne w₀
    let d' := wPR.length / 2
    have hd_len' : wPR.length = 2 * d' + a.val := (collapseDoubleZeroOne_length_mod_two hc₀ hz₀).1
    let R' := highestWordEquivBoundedDiag a d'
      ⟨wPR, f1HighestCanonWordEquiv_wordIsF1Highest hc hhigh, hd_len'⟩
    let hex := exists_canon_mult_of_canon hc
    let mult' := Classical.choose hex
    have hspec' := Classical.choose_spec hex
    have hm' : mult'.length = 2 * d' + a.val := by
      rw [hspec'.1, spotsOfWord_length hc₀ hz₀]
    let Q' := ofMultOfQ mult'
    have hQ' : Q'.rowLen 0 ≤ 2 * d' + a.val := hm' ▸ ofMultOfQ_rowLen_le mult'
    (⟨d', (R', ⟨Q', hQ'⟩)⟩ : DecompSigma a) = ⟨d, (R, Q)⟩ := by
  intro w₀ hc₀ hz₀ wPR d' hd_len' R' hex mult' hspec' hm' Q' hQ'
  set wPR₀ := ((highestWordEquivBoundedDiag a d).symm R).1
  set w₀₀ := doubleZeroOne wPR₀
  have hwPR₀_len : wPR₀.length = 2 * d + a.val := ((highestWordEquivBoundedDiag a d).symm R).2.2
  have hc₀₀ : IsCanonWord a w₀₀ := isCanonWord_doubleZeroOne (by
    have ha : a.val < 2 := a.isLt
    omega)
  have hz₀₀ : ZeroZeroOneOneProp w₀₀ := zeroZeroOneOneProp_doubleZeroOne wPR₀
  set mult := multOfQ (2 * d + a.val) Q.1
  have hm_len : mult.length = (spotsOfWord a w₀₀).length := by
    rw [multOfQ_length, spotsOfWord_length hc₀₀ hz₀₀, collapseDoubleZeroOne_doubleZeroOne]
    have hlen : wPR₀.length = 2 * d + a.val := hwPR₀_len
    omega
  have hw₀_rec : w₀ = w₀₀ := by
    dsimp only [w₀]
    rw [hw]
    exact removeRemovableBlocks_eq_of_insertSpots hc₀₀ hz₀₀ hm_len
  have hwPR_rec : wPR = wPR₀ := by
    dsimp only [wPR]
    rw [hw₀_rec, collapseDoubleZeroOne_doubleZeroOne]
  have hd_rec : d' = d := by
    dsimp only [d']
    rw [hwPR_rec, hwPR₀_len]
    have ha : a.val < 2 := a.isLt
    omega
  have hmult'_len : mult'.length = (spotsOfWord a w₀₀).length := by
    rw [hspec'.1, spotsOfWord_length hc₀ hz₀, hw₀_rec, ← spotsOfWord_length hc₀₀ hz₀₀]
  have hmult'_eq : mult' = mult := by
    apply insertSpots_injective _ hmult'_len hm_len
    have h1 : w = insertSpots a w₀ mult' := hspec'.2
    rw [hw₀_rec] at h1
    exact h1.symm.trans hw
  refine Sigma.ext hd_rec ?_
  subst hd_rec
  refine heq_of_eq (Prod.ext ?_ (Subtype.ext ?_))
  · dsimp only [R']
    have hsub : (⟨wPR, f1HighestCanonWordEquiv_wordIsF1Highest hc hhigh, hd_len'⟩ :
        {u : List Bool // wordIsF1Highest u ∧ u.length = 2 * d' + a.val}) =
        (highestWordEquivBoundedDiag a d').symm R :=
      Subtype.ext hwPR_rec
    rw [hsub, (highestWordEquivBoundedDiag a d').apply_symm_apply]
  · dsimp only [Q']
    rw [hmult'_eq]
    exact ofMultOfQ_multOfQ Q.2

/-- Equivalence between `f̃₁`-highest canonical bit words `w`
(`IsCanonWord a w ∧ wordIsF1Highest w`) and decomposition tuples `DecompSigma a`. -/
noncomputable def f1HighestCanonWordEquivDecompSigma (a : Fin 2) :
    {w : List Bool // IsCanonWord a w ∧ wordIsF1Highest w} ≃ DecompSigma a where
  toFun w :=
    let w₀ := removeRemovableBlocks a w.1
    let hc₀ : IsCanonWord a w₀ := isCanonWord_removeRemovableBlocks w.2.1
    let hz₀ : ZeroZeroOneOneProp w₀ := zeroZeroOneOneProp_removeRemovableBlocks w.2.1
    let wPR := collapseDoubleZeroOne w₀
    let d := wPR.length / 2
    have hd_len : wPR.length = 2 * d + a.val := (collapseDoubleZeroOne_length_mod_two hc₀ hz₀).1
    let R := highestWordEquivBoundedDiag a d
      ⟨wPR, f1HighestCanonWordEquiv_wordIsF1Highest w.2.1 w.2.2, hd_len⟩
    let hex := exists_canon_mult_of_canon w.2.1
    let mult := Classical.choose hex
    have hspec := Classical.choose_spec hex
    have hm' : mult.length = 2 * d + a.val := by
      rw [hspec.1, spotsOfWord_length hc₀ hz₀]
    let Q := ofMultOfQ mult
    have hQ : Q.rowLen 0 ≤ 2 * d + a.val := hm' ▸ ofMultOfQ_rowLen_le mult
    ⟨d, (R, ⟨Q, hQ⟩)⟩
  invFun x :=
    let d := x.1
    let R := x.2.1
    let Q := x.2.2
    let wPR := ((highestWordEquivBoundedDiag a d).symm R).1
    have hwPR_high : wordIsF1Highest wPR := ((highestWordEquivBoundedDiag a d).symm R).2.1
    have hwPR_len : wPR.length = 2 * d + a.val := ((highestWordEquivBoundedDiag a d).symm R).2.2
    have hwPR_mod : wPR.length % 2 = a.val := by
      have ha : a.val < 2 := a.isLt
      omega
    let w₀ := doubleZeroOne wPR
    have hc₀ : IsCanonWord a w₀ := isCanonWord_doubleZeroOne hwPR_mod
    let mult := multOfQ (2 * d + a.val) Q.1
    let w := insertSpots a w₀ mult
    have hc : IsCanonWord a w := isCanonWord_insertSpots hc₀ mult
    have hhigh : wordIsF1Highest w := by
      apply wordIsF1Highest_insertSpots ((isCanonWord_iff a w₀).mp hc₀).1 mult
      exact (wordIsF1Highest_doubleZeroOne_iff wPR).mpr hwPR_high
    ⟨w, hc, hhigh⟩
  left_inv w := by
    ext1
    dsimp only
    set w₀ := removeRemovableBlocks a w.1
    have hc₀ : IsCanonWord a w₀ := isCanonWord_removeRemovableBlocks w.2.1
    have hz₀ : ZeroZeroOneOneProp w₀ := zeroZeroOneOneProp_removeRemovableBlocks w.2.1
    set mult := Classical.choose (exists_canon_mult_of_canon w.2.1)
    have hspec := Classical.choose_spec (exists_canon_mult_of_canon w.2.1)
    have hm_len : mult.length = 2 * ((collapseDoubleZeroOne w₀).length / 2) + a.val := by
      have h2 := spotsOfWord_length hc₀ hz₀
      have h3 := (collapseDoubleZeroOne_length_mod_two hc₀ hz₀).1
      rw [hspec.1, h2, h3]
    have hsymm : ((highestWordEquivBoundedDiag a ((collapseDoubleZeroOne w₀).length / 2)).symm
        (highestWordEquivBoundedDiag a ((collapseDoubleZeroOne w₀).length / 2)
          ⟨collapseDoubleZeroOne w₀, f1HighestCanonWordEquiv_wordIsF1Highest w.2.1 w.2.2,
            (collapseDoubleZeroOne_length_mod_two hc₀ hz₀).1⟩)).1 =
        collapseDoubleZeroOne w₀ :=
      congrArg Subtype.val ((highestWordEquivBoundedDiag a _).left_inv _)
    rw [hsymm, doubleZeroOne_collapseDoubleZeroOne hz₀, ← hm_len, multOfQ_ofMultOfQ, ← hspec.2]
  right_inv x := by
    rcases x with ⟨d, ⟨R, Q⟩⟩
    dsimp only
    set wPR := ((highestWordEquivBoundedDiag a d).symm R).1
    have hwPR_high : wordIsF1Highest wPR := ((highestWordEquivBoundedDiag a d).symm R).2.1
    have hwPR_len : wPR.length = 2 * d + a.val := ((highestWordEquivBoundedDiag a d).symm R).2.2
    have hwPR_mod : wPR.length % 2 = a.val := by
      have ha : a.val < 2 := a.isLt
      omega
    have hc₀ : IsCanonWord a (doubleZeroOne wPR) := isCanonWord_doubleZeroOne hwPR_mod
    have hc : IsCanonWord a (insertSpots a (doubleZeroOne wPR) (multOfQ (2 * d + a.val) Q.1)) :=
      isCanonWord_insertSpots hc₀ _
    have hhigh : wordIsF1Highest
        (insertSpots a (doubleZeroOne wPR) (multOfQ (2 * d + a.val) Q.1)) :=
      wordIsF1Highest_insertSpots ((isCanonWord_iff a _).mp hc₀).1 _
        ((wordIsF1Highest_doubleZeroOne_iff wPR).mpr hwPR_high)
    exact f1HighestCanonWordEquiv_toFun_eq a d R Q _ rfl hc hhigh

private lemma f1HighestCanonWordEquivDecompSigma_symm_apply {a : Fin 2} (μ : YoungDiagram) :
    ((f1HighestCanonWordEquivDecompSigma a).symm (partitionDecompEquiv a μ)).1 =
      encodeWord a μ := by
  rw [partitionDecompEquiv_apply]
  change insertSpots a (doubleZeroOne ((highestWordEquivBoundedDiag a (durfeeRect a μ)).symm
      ⟨residualDiag a μ, residualDiag_colLen_le a μ, residualDiag_rowLen_le a μ⟩).1)
      (multOfQ (2 * durfeeRect a μ + a.val) (insertData a μ)) = encodeWord a μ
  rw [highestWordEquivBoundedDiag_symm_pPrime, ← pRPlusDWord_def, ← encodeWord_def]

/-- Equivalence between `YoungDiagram` and `{p : KyotoPath a // IsF1Highest p}`, realizing
Miyazawa–Takagi's main bijection $p(\bullet; \Lambda_a)$ and its inverse. -/
noncomputable def partitionEquivF1Highest (a : Fin 2) :
    YoungDiagram ≃ {p : KyotoPath a // IsF1Highest p} where
  toFun μ := ⟨encodePath a μ, isF1Highest_encodePath a μ⟩
  invFun p :=
    let w : {w : List Bool // IsCanonWord a w ∧ wordIsF1Highest w} :=
      ⟨toWord p.1, toWord_isCanonWord p.1, (isF1Highest_iff p.1).mp p.2⟩
    (partitionDecompEquiv a).symm (f1HighestCanonWordEquivDecompSigma a w)
  left_inv μ := by
    dsimp only
    set w : {w : List Bool // IsCanonWord a w ∧ wordIsF1Highest w} :=
      ⟨toWord (encodePath a μ), toWord_isCanonWord (encodePath a μ),
        (isF1Highest_iff (encodePath a μ)).mp (isF1Highest_encodePath a μ)⟩
    have hsymm : (f1HighestCanonWordEquivDecompSigma a).symm (partitionDecompEquiv a μ) = w :=
      Subtype.ext ((f1HighestCanonWordEquivDecompSigma_symm_apply μ).trans
        (toWord_encodePath a μ).symm)
    have hdecomp : f1HighestCanonWordEquivDecompSigma a w = partitionDecompEquiv a μ := by
      apply (f1HighestCanonWordEquivDecompSigma a).symm.injective
      rw [(f1HighestCanonWordEquivDecompSigma a).symm_apply_apply]
      exact hsymm.symm
    rw [hdecomp]
    exact (partitionDecompEquiv a).left_inv μ
  right_inv p := by
    ext1
    dsimp only
    set w : {w : List Bool // IsCanonWord a w ∧ wordIsF1Highest w} :=
      ⟨toWord p.1, toWord_isCanonWord p.1, (isF1Highest_iff p.1).mp p.2⟩
    set x := f1HighestCanonWordEquivDecompSigma a w
    set μ := (partitionDecompEquiv a).symm x
    have hx_eq : partitionDecompEquiv a μ = x := (partitionDecompEquiv a).apply_symm_apply x
    have henc : encodeWord a μ = toWord p.1 := by
      rw [← f1HighestCanonWordEquivDecompSigma_symm_apply μ, hx_eq]
      exact congrArg Subtype.val ((f1HighestCanonWordEquivDecompSigma a).left_inv w)
    rw [encodePath_def]
    simp_rw [henc]
    exact ofWord_toWord p.1

/-- Inverse map `decodePath a : KyotoPath a → YoungDiagram` to `encodePath a`. -/
noncomputable def decodePath (a : Fin 2) (p : KyotoPath a) : YoungDiagram :=
  @dite _ (IsF1Highest p) (Classical.propDecidable (IsF1Highest p))
    (fun hp ↦ (partitionEquivF1Highest a).symm ⟨p, hp⟩) (fun _ ↦ ⊥)

private lemma decodePath_eq_of_isF1Highest {a : Fin 2} {p : KyotoPath a} (hp : IsF1Highest p) :
    decodePath a p = (partitionEquivF1Highest a).symm ⟨p, hp⟩ := by
  dsimp only [decodePath]
  exact dite_eq_left hp

@[simp] theorem partitionEquivF1Highest_apply (a : Fin 2) (μ : YoungDiagram) :
    (partitionEquivF1Highest a μ).1 = encodePath a μ := (rfl)

@[simp] theorem decodePath_encodePath (a : Fin 2) (μ : YoungDiagram) :
    decodePath a (encodePath a μ) = μ := by
  rw [decodePath_eq_of_isF1Highest (isF1Highest_encodePath a μ)]
  exact (partitionEquivF1Highest a).left_inv μ

theorem encodePath_decodePath {a : Fin 2} {p : KyotoPath a} (hp : IsF1Highest p) :
    encodePath a (decodePath a p) = p := by
  rw [decodePath_eq_of_isF1Highest hp]
  exact congrArg Subtype.val ((partitionEquivF1Highest a).right_inv ⟨p, hp⟩)

/-! ### 2. Main Bijections of §1, §7.1, and §7.2 -/

private lemma ofPartition_mem_PSet_iff_0 (n r : ℕ) (p : Nat.Partition n) :
    sqrank (ofPartition p) = r ↔ encodePath 0 (ofPartition p) ∈ PSet 0 n (2 * r + 1) := by
  rw [mem_PSet_iff, leftEnergy_encodePath, card_ofPartition, repDim_encodePath, sqrank_def]
  simp only [isF1Highest_encodePath, Fin.val_zero, add_zero, true_and]
  omega

private lemma ofPartition_mem_PSet_iff_1 (n r' : ℕ) (p : Nat.Partition n) :
    rerank (ofPartition p) = r' ↔ encodePath 1 (ofPartition p) ∈ PSet 1 n (2 * r' + 2) := by
  rw [mem_PSet_iff, leftEnergy_encodePath, card_ofPartition, repDim_encodePath, rerank_def]
  simp only [isF1Highest_encodePath, Fin.val_one, true_and]
  omega

private lemma toPartition_eq_of_ofPartition_eq {n : ℕ} {μ : YoungDiagram} {p : Nat.Partition n}
    (hcard : μ.card = n) (h : μ = ofPartition p) : μ.toPartition hcard = p := by
  subst h
  exact toPartition_ofPartition

/-- Bijection $\mathcal{P}_{\mathrm{sq}}(n, r) \simeq \mathcal{P}_{\Lambda_0}(n, 2r + 1)$
between partitions of `n` with `sqrank = r` and `f̃₁`-highest paths of degree `n` generating
a `(2r + 1)`-dimensional $\mathfrak{sl}_2$-module (§1, §7.1). -/
noncomputable def psqEquivPSet (n r : ℕ) : PSq n r ≃ PSet 0 n (2 * r + 1) where
  toFun p := ⟨encodePath 0 (ofPartition p.1), (ofPartition_mem_PSet_iff_0 n r p.1).mp p.2⟩
  invFun q :=
    have hq := (mem_PSet_iff.mp q.2)
    let μ := decodePath 0 q.1
    have hcard : μ.card = n := by
      have := leftEnergy_encodePath 0 μ
      rw [encodePath_decodePath hq.1, hq.2.1] at this
      exact this.symm
    let p := μ.toPartition hcard
    have hsq : sqrank (ofPartition p) = r := by
      rw [ofPartition_mem_PSet_iff_0, ofPartition_toPartition hcard, encodePath_decodePath hq.1]
      exact q.2
    ⟨p, hsq⟩
  left_inv p := by
    ext1
    dsimp only
    exact toPartition_eq_of_ofPartition_eq _ (decodePath_encodePath 0 (ofPartition p.1))
  right_inv q := by
    ext1
    dsimp only
    have hq := (mem_PSet_iff.mp q.2)
    rw [ofPartition_toPartition]
    exact encodePath_decodePath hq.1

/-- Bijection $\mathcal{P}_{\mathrm{re}}(n, r') \simeq \mathcal{P}_{\Lambda_1}(n, 2r' + 2)$
between partitions of `n` with `rerank = r'` and `f̃₁`-highest paths of degree `n` generating
a `(2r' + 2)`-dimensional $\mathfrak{sl}_2$-module (§1, §7.1). -/
noncomputable def preEquivPSet (n r' : ℕ) : PRe n r' ≃ PSet 1 n (2 * r' + 2) where
  toFun p := ⟨encodePath 1 (ofPartition p.1), (ofPartition_mem_PSet_iff_1 n r' p.1).mp p.2⟩
  invFun q :=
    have hq := (mem_PSet_iff.mp q.2)
    let μ := decodePath 1 q.1
    have hcard : μ.card = n := by
      have := leftEnergy_encodePath 1 μ
      rw [encodePath_decodePath hq.1, hq.2.1] at this
      exact this.symm
    let p := μ.toPartition hcard
    have hre : rerank (ofPartition p) = r' := by
      rw [ofPartition_mem_PSet_iff_1, ofPartition_toPartition hcard, encodePath_decodePath hq.1]
      exact q.2
    ⟨p, hre⟩
  left_inv p := by
    ext1
    dsimp only
    exact toPartition_eq_of_ofPartition_eq _ (decodePath_encodePath 1 (ofPartition p.1))
  right_inv q := by
    ext1
    dsimp only
    have hq := (mem_PSet_iff.mp q.2)
    rw [ofPartition_toPartition]
    exact encodePath_decodePath hq.1

/-- Bijection $\mathcal{P}_{\mathrm{sq}}(n, r) \simeq \mathcal{C}_{\Lambda_0}(n, 2r + 1)$
between partitions of `n` with `sqrank = r` and `(2r + 1)`-vertex connected components of
degree `n` in $B(\Lambda_0)$ (§7.2). -/
noncomputable def psqEquivCSet (n r : ℕ) : PSq n r ≃ CSet 0 n (2 * r + 1) :=
  (psqEquivPSet n r).trans (psetEquivCSet 0 n (2 * r + 1))

/-- Bijection $\mathcal{P}_{\mathrm{re}}(n, r') \simeq \mathcal{C}_{\Lambda_1}(n, 2r' + 2)$
between partitions of `n` with `rerank = r'` and `(2r' + 2)`-vertex connected components of
degree `n` in $B(\Lambda_1)$ (§7.2). -/
noncomputable def preEquivCSet (n r' : ℕ) : PRe n r' ≃ CSet 1 n (2 * r' + 2) :=
  (preEquivPSet n r').trans (psetEquivCSet 1 n (2 * r' + 2))

private lemma fStat_of_encodePathAlt {a : Fin 2} (μ : YoungDiagram) :
    fStat a μ = (kyotoCrystal a).ε sl2SimpleNode (encodePathAlt a μ) := by
  have he := encodePath_eq_eIter_encodePathAlt a μ
  have hε := (kyotoCrystal a).ε_of_eIter_eq_some he
  have hhigh : (kyotoCrystal a).ε sl2SimpleNode (encodePath a μ) = 0 := by
    have h := (isF1Highest_iff (encodePath a μ)).mp (isF1Highest_encodePath a μ)
    rw [kyotoCrystal_ε, ← wordIsF1Highest_iff_wordEps1_eq_zero]
    exact h
  omega

/-- Bijection $\mathscr{P} \simeq \mathcal{P}_{\Lambda_a}$ mapping each partition $\mu$ to the
zero-weight representative $p'(\mu; \Lambda_a) = \tilde{f}_1^{f^{(a)}(\mu)} p(\mu; \Lambda_a)$
(§7.2). -/
noncomputable def partitionEquivPWeightSet (a : Fin 2) : YoungDiagram ≃ PWeightSet a where
  toFun μ := ⟨encodePathAlt a μ, encodePathAlt_mem_PWeightSet a μ⟩
  invFun p :=
    let r := (kyotoCrystal a).ε sl2SimpleNode p.1
    let q := ((kyotoCrystal a).eIter sl2SimpleNode r p.1).get
      ((kyotoCrystal a).isSome_eIter_iff.mpr (le_refl r))
    decodePath a q
  left_inv μ := by
    dsimp only
    set r := (kyotoCrystal a).ε sl2SimpleNode (encodePathAlt a μ)
    have hr : r = fStat a μ := (fStat_of_encodePathAlt μ).symm
    have he : (kyotoCrystal a).eIter sl2SimpleNode r (encodePathAlt a μ) =
        some (encodePath a μ) := by
      rw [hr]
      exact encodePath_eq_eIter_encodePathAlt a μ
    rw [option_get_eq_of_eq_some he, decodePath_encodePath]
  right_inv p := by
    ext1
    dsimp only
    set r := (kyotoCrystal a).ε sl2SimpleNode p.1
    set q := ((kyotoCrystal a).eIter sl2SimpleNode r p.1).get
      ((kyotoCrystal a).isSome_eIter_iff.mpr (le_refl r))
    have hq_spec : (kyotoCrystal a).eIter sl2SimpleNode r p.1 = some q :=
      (Option.some_get _).symm
    have hq_high : IsF1Highest q := by
      rw [isF1Highest_def, isHighestWeight_iff_forall_ε_eq_zero]
      intro i
      rw [sl2SimpleNode_eq i]
      have := (kyotoCrystal a).ε_of_eIter_eq_some hq_spec
      omega
    set μ := decodePath a q
    have hq_enc : encodePath a μ = q := encodePath_decodePath hq_high
    have hf_q : (kyotoCrystal a).fIter sl2SimpleNode r q = some p.1 :=
      (kyotoCrystal a).fIter_eq_some_iff.mpr hq_spec
    have hr_f : fStat a μ = r := by
      have hφ_p : (kyotoCrystal a).φ sl2SimpleNode p.1 = r + a.val :=
        (mem_PWeightSet_iff.mp p.2)
      have hφ_q : (kyotoCrystal a).φ sl2SimpleNode q = 2 * r + a.val := by
        have := (kyotoCrystal a).φ_of_fIter_eq_some hf_q
        omega
      have hrep : repDim q = 2 * fStat a μ + 1 + a.val := by
        rw [← hq_enc, repDim_encodePath]
      rw [repDim_eq_φ_add_one hq_high] at hrep
      omega
    have hf_alt : (kyotoCrystal a).fIter sl2SimpleNode (fStat a μ) (encodePath a μ) =
        some (encodePathAlt a μ) :=
      (kyotoCrystal a).fIter_eq_some_iff.mpr (encodePath_eq_eIter_encodePathAlt a μ)
    rw [hq_enc, hr_f, hf_q, Option.some.injEq] at hf_alt
    exact hf_alt.symm

@[simp] theorem partitionEquivPWeightSet_apply (a : Fin 2) (μ : YoungDiagram) :
    (partitionEquivPWeightSet a μ).1 = encodePathAlt a μ := (rfl)

theorem leftEnergy_partitionEquivPWeightSet (a : Fin 2) (μ : YoungDiagram) :
    leftEnergy (partitionEquivPWeightSet a μ).1 = μ.card := by
  rw [partitionEquivPWeightSet_apply, leftEnergy_encodePathAlt]

/-! ### 3. Section 1 Branching Function Identities and Degree-4 Components -/

/-- Exponent sum identity for $a = 0$ in \eqref{branchingFunction}:
$1 + 3 + \cdots + (2r - 1) = r^2$. -/
theorem branchingExponent_zero (r : ℕ) :
    ∑ j ∈ Finset.range r, (2 * j + 1) = r ^ 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Exponent sum identity for $a = 1$ in \eqref{branchingFunction}:
$2 + 4 + \cdots + 2r = r(r + 1)$. -/
theorem branchingExponent_one (r : ℕ) :
    ∑ j ∈ Finset.range r, (2 * j + 2) = r * (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Partial denominator cancellation identity for $a = 0$ in \eqref{branchingFunction}. -/
theorem branchingPartialProduct_zero {R : Type*} [CommRing R] (q : R) (r M : ℕ)
    (hM : 2 * r + 1 ≤ M) :
    (1 - q ^ (2 * r + 1)) *
        (∏ m ∈ (Finset.Icc 1 M).erase (2 * r + 1), (1 - q ^ m)) =
      ∏ m ∈ Finset.Icc 1 M, (1 - q ^ m) :=
  Finset.mul_prod_erase (Finset.Icc 1 M) (fun m ↦ 1 - q ^ m)
    (Finset.mem_Icc.mpr ⟨by omega, hM⟩)

/-- Partial denominator cancellation identity for $a = 1$ in \eqref{branchingFunction}. -/
theorem branchingPartialProduct_one {R : Type*} [CommRing R] (q : R) (r M : ℕ)
    (hM : 2 * r + 2 ≤ M) :
    (1 - q ^ (2 * r + 2)) *
        (∏ m ∈ (Finset.Icc 1 M).erase (2 * r + 2), (1 - q ^ m)) =
      ∏ m ∈ Finset.Icc 1 M, (1 - q ^ m) :=
  Finset.mul_prod_erase (Finset.Icc 1 M) (fun m ↦ 1 - q ^ m)
    (Finset.mem_Icc.mpr ⟨by omega, hM⟩)

/-- Degree-`n` count of `(2r + 1)`-dim `f̃₁`-highest paths in `B(Λ₀)` equals `|PSq n r|`. -/
theorem natCard_PSet_zero_eq_card_psq (n r : ℕ) :
    Nat.card (PSet 0 n (2 * r + 1)) = Fintype.card (PSq n r) :=
  (Nat.card_congr (psqEquivPSet n r).symm).trans Nat.card_eq_fintype_card

/-- Degree-`n` count of `(2r + 1)`-dim `f̃₁`-components in `B(Λ₀)` equals `|PSq n r|`. -/
theorem natCard_CSet_zero_eq_card_psq (n r : ℕ) :
    Nat.card (CSet 0 n (2 * r + 1)) = Fintype.card (PSq n r) :=
  (Nat.card_congr (psqEquivCSet n r).symm).trans Nat.card_eq_fintype_card

/-- Degree-`n` count of `(2r + 1)`-dim `f̃₁`-highest paths in `B(Λ₀)` equals `oddMex = 2r + 1`. -/
theorem natCard_PSet_zero_eq_card_oddMex (n r : ℕ) :
    Nat.card (PSet 0 n (2 * r + 1)) = Fintype.card {p : Nat.Partition n // oddMex p = 2 * r + 1} :=
  (natCard_PSet_zero_eq_card_psq n r).trans (card_psq_eq_card_oddMex n r)

/-- Degree-`n` count of `(2r' + 2)`-dim `f̃₁`-highest paths in `B(Λ₁)` equals `|PRe n r'|`. -/
theorem natCard_PSet_one_eq_card_pre (n r' : ℕ) :
    Nat.card (PSet 1 n (2 * r' + 2)) = Fintype.card (PRe n r') :=
  (Nat.card_congr (preEquivPSet n r').symm).trans Nat.card_eq_fintype_card

/-- Degree-`n` count of `(2r' + 2)`-dim `f̃₁`-components in `B(Λ₁)` equals `|PRe n r'|`. -/
theorem natCard_CSet_one_eq_card_pre (n r' : ℕ) :
    Nat.card (CSet 1 n (2 * r' + 2)) = Fintype.card (PRe n r') :=
  (Nat.card_congr (preEquivCSet n r').symm).trans Nat.card_eq_fintype_card

/-- Degree-`n` count of `(2r' + 2)`-dim `f̃₁`-highest paths in `B(Λ₁)` equals `evenMex = 2r'+2`. -/
theorem natCard_PSet_one_eq_card_evenMex (n r' : ℕ) :
    Nat.card (PSet 1 n (2 * r' + 2)) =
      Fintype.card {p : Nat.Partition n // evenMex p = 2 * r' + 2} :=
  (natCard_PSet_one_eq_card_pre n r').trans (card_pre_eq_card_evenMex n r')

/-- Generating series for `PSet 0 n (2 * r + 1)` via `Nat.Partition.partitionSeries`. -/
theorem powerSeriesMk_card_PSet_zero {R : Type*} [CommRing R] (r : ℕ) :
    PowerSeries.mk (fun n ↦ (Nat.card (PSet 0 n (2 * r + 1)) : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (r ^ 2) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r + 1)) *
        Nat.Partition.partitionSeries R := by
  simp_rw [natCard_PSet_zero_eq_card_psq]; exact powerSeriesMk_card_psq r

/-- Generating series for `CSet 0 n (2 * r + 1)` via `Nat.Partition.partitionSeries`. -/
theorem powerSeriesMk_card_CSet_zero {R : Type*} [CommRing R] (r : ℕ) :
    PowerSeries.mk (fun n ↦ (Nat.card (CSet 0 n (2 * r + 1)) : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (r ^ 2) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r + 1)) *
        Nat.Partition.partitionSeries R := by
  simp_rw [natCard_CSet_zero_eq_card_psq]; exact powerSeriesMk_card_psq r

/-- Generating series for `PSet 1 n (2 * r' + 2)` via `Nat.Partition.partitionSeries`. -/
theorem powerSeriesMk_card_PSet_one {R : Type*} [CommRing R] (r' : ℕ) :
    PowerSeries.mk (fun n ↦ (Nat.card (PSet 1 n (2 * r' + 2)) : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (r' * (r' + 1)) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r' + 2)) *
        Nat.Partition.partitionSeries R := by
  simp_rw [natCard_PSet_one_eq_card_pre]; exact powerSeriesMk_card_pre r'

/-- Generating series for `CSet 1 n (2 * r' + 2)` via `Nat.Partition.partitionSeries`. -/
theorem powerSeriesMk_card_CSet_one {R : Type*} [CommRing R] (r' : ℕ) :
    PowerSeries.mk (fun n ↦ (Nat.card (CSet 1 n (2 * r' + 2)) : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (r' * (r' + 1)) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r' + 2)) *
        Nat.Partition.partitionSeries R := by
  simp_rw [natCard_CSet_one_eq_card_pre]; exact powerSeriesMk_card_pre r'

/-- Infinite Euler-product branching-function identity for $a = 0$ in \eqref{branchingFunction}:
$b^{V(\Lambda_0)}_{2r\overline{\Lambda}_1}(q) = \frac{q^{r^2}(1 - q^{2r+1})}{(q;q)_\infty}
= \frac{q^{1 + 3 + \cdots + (2r-1)}}{\prod_{m=1, m \ne 2r+1}^\infty (1 - q^m)}$. -/
theorem branchingSeries_zero_eq {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (r : ℕ) :
    PowerSeries.mk (fun n ↦ (Nat.card (PSet 0 n (2 * r + 1)) : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (r ^ 2) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r + 1)) *
        Ring.inverse (∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1))) ∧
    (PowerSeries.X : R⟦X⟧) ^ (r ^ 2) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r + 1)) *
        Ring.inverse (∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1))) =
      (PowerSeries.X : R⟦X⟧) ^ (∑ j ∈ Finset.range r, (2 * j + 1)) *
        Ring.inverse (∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ 2 * r + 1},
          (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)) := by
  refine ⟨?_, ?_⟩
  · rw [powerSeriesMk_card_PSet_zero, ringInverse_tprod_one_sub_X_pow]
  · rw [ringInverse_tprod_one_sub_X_pow,
      ringInverse_tprod_one_sub_X_pow_excl (k := 2 * r + 1) (by omega),
      branchingExponent_zero r, mul_assoc]

/-- Infinite Euler-product branching-function identity for $a = 1$ in \eqref{branchingFunction}:
$b^{V(\Lambda_1)}_{(2r'+1)\overline{\Lambda}_1}(q)
= \frac{q^{r'(r'+1)}(1 - q^{2r'+2})}{(q;q)_\infty}
= \frac{q^{2 + 4 + \cdots + 2r'}}{\prod_{m=1, m \ne 2r'+2}^\infty (1 - q^m)}$. -/
theorem branchingSeries_one_eq {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (r' : ℕ) :
    PowerSeries.mk (fun n ↦ (Nat.card (PSet 1 n (2 * r' + 2)) : R)) =
      (PowerSeries.X : R⟦X⟧) ^ (r' * (r' + 1)) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r' + 2)) *
        Ring.inverse (∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1))) ∧
    (PowerSeries.X : R⟦X⟧) ^ (r' * (r' + 1)) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r' + 2)) *
        Ring.inverse (∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1))) =
      (PowerSeries.X : R⟦X⟧) ^ (∑ j ∈ Finset.range r', (2 * j + 2)) *
        Ring.inverse (∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ 2 * r' + 2},
          (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)) := by
  refine ⟨?_, ?_⟩
  · rw [powerSeriesMk_card_PSet_one, ringInverse_tprod_one_sub_X_pow]
  · rw [ringInverse_tprod_one_sub_X_pow,
      ringInverse_tprod_one_sub_X_pow_excl (k := 2 * r' + 2) (by omega),
      branchingExponent_one r', mul_assoc]

/-- Cleared-denominator infinite Euler-product form of `branchingSeries_zero_eq`. -/
theorem branchingSeries_zero_mul_tprod_eq {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (r : ℕ) :
    PowerSeries.mk (fun n ↦ (Nat.card (PSet 0 n (2 * r + 1)) : R)) *
        (∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ 2 * r + 1}, (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)) =
      (PowerSeries.X : R⟦X⟧) ^ (∑ j ∈ Finset.range r, (2 * j + 1)) ∧
    (PowerSeries.X : R⟦X⟧) ^ (r ^ 2) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r + 1)) *
        (∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ 2 * r + 1}, (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)) =
      (PowerSeries.X : R⟦X⟧) ^ (∑ j ∈ Finset.range r, (2 * j + 1)) *
        (∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1))) := by
  refine ⟨?_, ?_⟩
  · rw [powerSeriesMk_card_PSet_zero, branchingExponent_zero r]
    calc (PowerSeries.X : R⟦X⟧) ^ (r ^ 2) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r + 1)) *
          Nat.Partition.partitionSeries R *
          (∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ 2 * r + 1}, (1 - (PowerSeries.X : R⟦X⟧) ^ m.1))
        = (PowerSeries.X : R⟦X⟧) ^ (r ^ 2) * (Nat.Partition.partitionSeries R *
            ((1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r + 1)) *
              ∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ 2 * r + 1},
                (1 - (PowerSeries.X : R⟦X⟧) ^ m.1))) := by ring
      _ = (PowerSeries.X : R⟦X⟧) ^ (r ^ 2) := by
            rw [one_sub_X_pow_mul_tprod_one_sub_X_pow_excl_eq_pentagonal (by omega),
              Nat.Partition.partitionSeries_mul_pentagonalSeries, mul_one]
  · rw [branchingExponent_zero r, mul_assoc, one_sub_X_pow_mul_tprod_one_sub_X_pow_excl (by omega)]

/-- Cleared-denominator infinite Euler-product form of `branchingSeries_one_eq`. -/
theorem branchingSeries_one_mul_tprod_eq {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (r' : ℕ) :
    PowerSeries.mk (fun n ↦ (Nat.card (PSet 1 n (2 * r' + 2)) : R)) *
        (∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ 2 * r' + 2}, (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)) =
      (PowerSeries.X : R⟦X⟧) ^ (∑ j ∈ Finset.range r', (2 * j + 2)) ∧
    (PowerSeries.X : R⟦X⟧) ^ (r' * (r' + 1)) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r' + 2)) *
        (∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ 2 * r' + 2}, (1 - (PowerSeries.X : R⟦X⟧) ^ m.1)) =
      (PowerSeries.X : R⟦X⟧) ^ (∑ j ∈ Finset.range r', (2 * j + 2)) *
        (∏' m : ℕ, (1 - (PowerSeries.X : R⟦X⟧) ^ (m + 1))) := by
  refine ⟨?_, ?_⟩
  · rw [powerSeriesMk_card_PSet_one, branchingExponent_one r']
    calc (PowerSeries.X : R⟦X⟧) ^ (r' * (r' + 1)) * (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r' + 2)) *
          Nat.Partition.partitionSeries R *
          (∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ 2 * r' + 2}, (1 - (PowerSeries.X : R⟦X⟧) ^ m.1))
        = (PowerSeries.X : R⟦X⟧) ^ (r' * (r' + 1)) * (Nat.Partition.partitionSeries R *
            ((1 - (PowerSeries.X : R⟦X⟧) ^ (2 * r' + 2)) *
              ∏' m : {m : ℕ // 1 ≤ m ∧ m ≠ 2 * r' + 2},
                (1 - (PowerSeries.X : R⟦X⟧) ^ m.1))) := by ring
      _ = (PowerSeries.X : R⟦X⟧) ^ (r' * (r' + 1)) := by
            rw [one_sub_X_pow_mul_tprod_one_sub_X_pow_excl_eq_pentagonal (by omega),
              Nat.Partition.partitionSeries_mul_pentagonalSeries, mul_one]
  · rw [branchingExponent_one r', mul_assoc, one_sub_X_pow_mul_tprod_one_sub_X_pow_excl (by omega)]

private lemma durfeeRect_zero_eq {μ : YoungDiagram} {d : ℕ}
    (hlo : ∀ i < d, i < μ.rowLen i) (hhi : μ.rowLen d ≤ d) : durfeeRect 0 μ = d := by
  refine le_antisymm ?_ ?_
  · rw [← not_lt, lt_durfeeRect_iff, mem_iff_lt_rowLen]; omega
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact Nat.zero_le _
    · have hmem : (d - 1, d - 1) ∈ μ := mem_iff_lt_rowLen.mpr (hlo (d - 1) (by omega))
      have hlt : d - 1 < durfeeRect 0 μ := by
        rw [lt_durfeeRect_iff]; exact hmem
      omega

private lemma wordF1_toWord {a : Fin 2} {p q : KyotoPath a}
    (h : wordF1 (toWord p) = some (toWord q)) :
    (kyotoCrystal a).f sl2SimpleNode p = some q := by
  have h1 : ((kyotoCrystal a).f sl2SimpleNode p).map toWord = some (toWord q) := by
    rw [kyotoCrystal_f_map_toWord, h]
  cases hf : (kyotoCrystal a).f sl2SimpleNode p with
  | none => rw [hf] at h1; simp at h1
  | some r =>
    rw [hf, Option.map_some, Option.some.injEq] at h1
    rw [toWord_injective a h1]

private lemma crystal_f_ofWord_canon {a : Fin 2} {w₁ w₂ : List Bool}
    (hc₁ : IsCanonWord a w₁) (hc₂ : IsCanonWord a w₂) (hf : wordF1 w₁ = some w₂) :
    (kyotoCrystal a).f sl2SimpleNode (ofWord a w₁ ((isCanonWord_iff a w₁).mp hc₁).1) =
      some (ofWord a w₂ ((isCanonWord_iff a w₂).mp hc₂).1) := by
  apply wordF1_toWord
  rw [toWord_ofWord_canon w₁ hc₁, toWord_ofWord_canon w₂ hc₂]
  exact hf

private lemma stripRimHooks_one_row {c : ℕ} (hcpos : 0 < c) :
    let W := ofRowLens [c] (List.pairwise_singleton _ c).sortedGE
    (c ≤ 1 → stripRimHooks 2 W = (W, [])) ∧
    (2 ≤ c → stripRimHooks 2 W =
      let res := stripRimHooks 2 (ofRowLens [c - 2] (List.pairwise_singleton _ (c - 2)).sortedGE)
      (res.1, 2 :: res.2)) := by
  intro W
  have hW_rl : W.rowLens = [c] := rowLens_ofRowLens_eq_self (by simp [hcpos])
  have hW0 : W.rowLen 0 = c := by rw [← getD_rowLens, hW_rl]; rfl
  refine ⟨fun hle ↦ stripRimHooks_of_lt (by omega), fun hge ↦ ?_⟩
  have hcol : W.colLen (c - 2) = 1 := eq_of_forall_lt_iff fun k ↦ by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, ← getD_rowLens, hW_rl]
    rcases k with _ | k
    · simp; omega
    · simp
  have hstep : stripStep 2 W = ofRowLens [c - 2] (List.pairwise_singleton _ (c - 2)).sortedGE := by
    rw [stripStep_of_le (by omega)]
    refine rowLen_injective (funext fun i ↦ ?_)
    have hx : (0, W.rowLen 0 - 2) ∈ W := mem_iff_lt_rowLen.mpr (by omega)
    rw [rowLen_removeRimHook hx, removeRimHookRowLen_def, hW0, hcol]
    rcases i with _ | i
    · have h1 : ¬ (0 < (0, c - 2).1) := Nat.lt_irrefl 0
      have h2 : ¬ (0 + 1 < 1) := Nat.lt_irrefl 1
      have h3 : (0 + 1 = 1) := rfl
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
      change c - 2 = (ofRowLens [c - 2] (List.pairwise_singleton _ (c - 2)).sortedGE).rowLen 0
      rw [rowLen_ofRowLens ⟨0, by simp⟩]
      rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ← getD_rowLens, hW_rl]
      have h0 : (ofRowLens [c - 2] (List.pairwise_singleton _ (c - 2)).sortedGE).rowLen (i + 1) =
          0 := by
        rw [← Nat.le_zero, ← not_lt, ← mem_iff_lt_rowLen, mem_ofRowLens]
        rintro ⟨hlt, _⟩
        simp at hlt
      rw [h0]
      rfl
  have hhook : W.hookLength (0, W.rowLen 0 - 2) = 2 := by
    have hh := hookLength_stripStep (W := 2) (μ := W) (by decide) (by omega)
    rw [hW0, hcol] at hh
    rw [hW0]
    exact hh
  rw [stripRimHooks_of_le (by decide) (by omega), hstep, hhook]

private lemma stripRimHooks_row_two :
    let W := ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE
    stripRimHooks 2 W = (⊥, [2]) := by
  have h := (stripRimHooks_one_row (c := 2) (by decide)).2 le_rfl
  have hbot : ofRowLens [2 - 2] (List.pairwise_singleton _ (2 - 2)).sortedGE = ⊥ := by
    refine rowLen_injective (funext fun i ↦ ?_)
    rw [rowLen_bot]
    rcases i with _ | i
    · rw [rowLen_ofRowLens ⟨0, by simp⟩]; rfl
    · rw [← Nat.le_zero, ← not_lt, ← mem_iff_lt_rowLen, mem_ofRowLens]
      rintro ⟨hlt, _⟩
      simp at hlt
  dsimp only at h
  rw [hbot, stripRimHooks_bot] at h
  exact h

private lemma stripRimHooks_row_three :
    let W := ofRowLens [3] (List.pairwise_singleton _ 3).sortedGE
    stripRimHooks 2 W = (ofRowLens [1] (List.pairwise_singleton _ 1).sortedGE, [2]) := by
  have h := (stripRimHooks_one_row (c := 3) (by decide)).2 (by decide)
  have h1 : (ofRowLens [3 - 2] (List.pairwise_singleton _ (3 - 2)).sortedGE : YoungDiagram) =
      ofRowLens [1] (List.pairwise_singleton _ 1).sortedGE := by
    congr 1
  have h2 := (stripRimHooks_one_row (c := 1) (by decide)).1 le_rfl
  dsimp only at h
  rw [h1, h2] at h
  exact h

private lemma wordE1_replicate_true_false (n m : ℕ) :
    wordE1 (List.replicate (n + 1) true ++ List.replicate (m + 1) false) =
      some (List.replicate n true ++ List.replicate (m + 2) false) := by
  have h1 : wordEps1 (List.replicate (m + 1) false) = 0 := by
    induction m with
    | zero => simp [wordEps1_cons_false, wordEps1_nil]
    | succ m ih => rw [List.replicate_succ, wordEps1_cons_false, ih]
  have h3 : wordE1 (true :: List.replicate (m + 1) false) =
      some (false :: List.replicate (m + 1) false) := by
    rw [wordE1_cons_true, h1, ite_eq_left rfl]
  induction n with
  | zero =>
    simpa [List.replicate_succ] using h3
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    have hne : wordEps1 (List.replicate (n + 1) true ++ List.replicate (m + 1) false) ≠ 0 := by
      rw [List.replicate_succ, List.cons_append, wordEps1_cons_true]
      omega
    rw [wordE1_cons_true, ite_eq_right hne, ih]
    simp [List.replicate_succ]

private lemma wordE1Iter_replicate_true_false (d : ℕ) :
    wordE1Iter d (List.replicate d true ++ List.replicate d false) =
      some (List.replicate (2 * d) false) := by
  rcases d with _ | d
  · simp
  · suffices h : ∀ k ≤ d + 1,
        wordE1Iter k (List.replicate (d + 1) true ++ List.replicate (d + 1) false) =
          some (List.replicate (d + 1 - k) true ++ List.replicate (d + 1 + k) false) by
      simpa [show 2 * (d + 1) = d + 1 + (d + 1) by omega] using h (d + 1) le_rfl
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k ≤ d + 1 := by omega
      have ihk := ih hk'
      rw [wordE1Iter_eq_eIter, eIter_succ', ← wordE1Iter_eq_eIter, ihk, Option.bind_some,
        ← wordE1_def]
      have hr : d + 1 - k = (d - k) + 1 := by omega
      have hm : d + 1 + k = (d + k) + 1 := by omega
      rw [hr, hm, wordE1_replicate_true_false (d - k) (d + k)]
      have h1 : d + 1 - (k + 1) = d - k := by omega
      have h2 : d + 1 + (k + 1) = d + k + 2 := by omega
      rw [h1, h2]

private lemma rowMult_bot (k : ℕ) : (⊥ : YoungDiagram).rowMult k = 0 := by
  rw [rowMult_def, colLen_bot]
  simp

private lemma insertSpots_zero_four :
    insertSpots 0 [false, false, false, false] [0, 0, 0, 0] = [false, false, false, false] := by
  have hc : IsCanonWord 0 [false, false, false, false] :=
    (isCanonWord_iff 0 _).mpr ⟨rfl, by decide⟩
  have hdz : doubleZeroOne [false, false, false, false] = [false, false, false, false] := by
    simp only [doubleZeroOne_cons_false_false, doubleZeroOne_cons_false_singleton]
  have hz : ZeroZeroOneOneProp [false, false, false, false] := by
    rw [← hdz]; exact zeroZeroOneOneProp_doubleZeroOne [false, false, false, false]
  have hlen : (spotsOfWord 0 [false, false, false, false]).length = 4 := by
    rw [spotsOfWord_length hc hz, ← hdz, collapseDoubleZeroOne_doubleZeroOne]
    decide
  have hrep : List.replicate (spotsOfWord 0 [false, false, false, false]).length 0 =
      [0, 0, 0, 0] := by rw [hlen]; rfl
  rw [← hrep]
  exact insertSpots_zero rfl

private lemma insertSpots_two_aux (c₁ c₂ : ℕ) :
    insertSpots 0 [false, false] [c₁, c₂] =
      [false, false] ++ repeatPair true false c₁ ++ repeatPair false true c₂ := by
  rw [insertSpots_def]
  have hdiv : ([false, false] : List Bool).length / 2 = 1 := rfl
  have h0 : (0 : Fin 2).val = 0 := rfl
  rw [hdiv, h0, ite_eq_right (by omega), List.nil_append, insertDownTo_succ, insertDownTo_zero,
    List.append_nil]
  have hb4 : bitAt 0 [false, false] 4 = false := by
    rw [bitAt_of_gt _ _ (by decide), groundBit_pos _ (by decide)]; decide
  have hb3 : bitAt 0 [false, false] 3 = true := by
    rw [bitAt_of_gt _ _ (by decide), groundBit_pos _ (by decide)]; decide
  have hb2 : bitAt 0 [false, false] 2 = false :=
    bitAt_of_mem _ _ (by decide) (by decide)
  have hb1 : bitAt 0 [false, false] 1 = false :=
    bitAt_of_mem _ _ (by decide) (by decide)
  have hb0 : bitAt 0 [false, false] 0 = false := bitAt_zero 0 _
  have hs2 : spotsAtGap 0 [false, false] 2 = [] := by
    simp only [spotsAtGap_def, isBlockSpot10_def, isBlockSpot01_def, blockAt_def, hb4, hb3, hb2]
    decide
  have hs1 : spotsAtGap 0 [false, false] 1 = [(1, false), (1, true)] := by
    simp only [spotsAtGap_def, isBlockSpot10_def, isBlockSpot01_def, blockAt_def, hb2, hb1, hb0]
    decide
  have hsp : spotsOfWord 0 [false, false] = [(1, false), (1, true)] := by
    rw [spotsOfWord_def, hdiv, spotsDownTo_succ, spotsDownTo_succ, spotsDownTo_zero, hs2, hs1]; rfl
  have hg2 : gapPairs 0 [false, false] [c₁, c₂] 2 = [] := by
    have hm1 : multAtSpot 0 [false, false] [c₁, c₂] (2, false) = 0 := by
      rw [multAtSpot_def, hsp]; rfl
    have hm2 : multAtSpot 0 [false, false] [c₁, c₂] (2, true) = 0 := by
      rw [multAtSpot_def, hsp]; rfl
    simp only [gapPairs_def, hb3, Bool.true_eq_false, ↓reduceIte, hm1, hm2, repeatPair_zero,
      List.append_nil]
  have hg1 : gapPairs 0 [false, false] [c₁, c₂] 1 =
      repeatPair true false c₁ ++ repeatPair false true c₂ := by
    have hm1 : multAtSpot 0 [false, false] [c₁, c₂] (1, false) = c₁ := by
      rw [multAtSpot_def, hsp]; rfl
    have hm2 : multAtSpot 0 [false, false] [c₁, c₂] (1, true) = c₂ := by
      rw [multAtSpot_def, hsp]; rfl
    simp only [gapPairs_def, hb1, ↓reduceIte, hm1, hm2]
  rw [hg2, hb2, hb1, hg1]
  simp only [List.nil_append, List.cons_append]

private lemma insertSpots_four_aux (c₁ c₂ : ℕ) :
    insertSpots 0 [false, false, true, true] [c₁, c₂] =
      [false, false] ++ repeatPair true false c₁ ++ [true, true] ++
        repeatPair false true c₂ := by
  rw [insertSpots_def]
  have hdiv : ([false, false, true, true] : List Bool).length / 2 = 2 := rfl
  have h0 : (0 : Fin 2).val = 0 := rfl
  rw [hdiv, h0, ite_eq_right (by omega), List.nil_append, insertDownTo_succ, insertDownTo_succ,
    insertDownTo_zero, List.append_nil]
  have hb6 : bitAt 0 [false, false, true, true] 6 = false := by
    rw [bitAt_of_gt _ _ (by decide), groundBit_pos _ (by decide)]; decide
  have hb5 : bitAt 0 [false, false, true, true] 5 = true := by
    rw [bitAt_of_gt _ _ (by decide), groundBit_pos _ (by decide)]; decide
  have hb4 : bitAt 0 [false, false, true, true] 4 = false :=
    bitAt_of_mem _ _ (by decide) (by decide)
  have hb3 : bitAt 0 [false, false, true, true] 3 = false :=
    bitAt_of_mem _ _ (by decide) (by decide)
  have hb2 : bitAt 0 [false, false, true, true] 2 = true :=
    bitAt_of_mem _ _ (by decide) (by decide)
  have hb1 : bitAt 0 [false, false, true, true] 1 = true :=
    bitAt_of_mem _ _ (by decide) (by decide)
  have hb0 : bitAt 0 [false, false, true, true] 0 = false := bitAt_zero 0 _
  have hs3 : spotsAtGap 0 [false, false, true, true] 3 = [] := by
    simp only [spotsAtGap_def, isBlockSpot10_def, isBlockSpot01_def, blockAt_def, hb6, hb5, hb4]
    decide
  have hs2 : spotsAtGap 0 [false, false, true, true] 2 = [(2, false)] := by
    simp only [spotsAtGap_def, isBlockSpot10_def, isBlockSpot01_def, blockAt_def, hb4, hb3, hb2]
    decide
  have hs1 : spotsAtGap 0 [false, false, true, true] 1 = [(1, true)] := by
    simp only [spotsAtGap_def, isBlockSpot10_def, isBlockSpot01_def, blockAt_def, hb2, hb1, hb0]
    decide
  have hsp : spotsOfWord 0 [false, false, true, true] = [(2, false), (1, true)] := by
    rw [spotsOfWord_def, hdiv, spotsDownTo_succ, spotsDownTo_succ, spotsDownTo_succ,
      spotsDownTo_zero, hs3, hs2, hs1]; rfl
  have hg3 : gapPairs 0 [false, false, true, true] [c₁, c₂] 3 = [] := by
    have hm1 : multAtSpot 0 [false, false, true, true] [c₁, c₂] (3, false) = 0 := by
      rw [multAtSpot_def, hsp]; rfl
    have hm2 : multAtSpot 0 [false, false, true, true] [c₁, c₂] (3, true) = 0 := by
      rw [multAtSpot_def, hsp]; rfl
    simp only [gapPairs_def, hb5, Bool.true_eq_false, ↓reduceIte, hm1, hm2, repeatPair_zero,
      List.append_nil]
  have hg2 : gapPairs 0 [false, false, true, true] [c₁, c₂] 2 = repeatPair true false c₁ := by
    have hm1 : multAtSpot 0 [false, false, true, true] [c₁, c₂] (2, false) = c₁ := by
      rw [multAtSpot_def, hsp]; rfl
    have hm2 : multAtSpot 0 [false, false, true, true] [c₁, c₂] (2, true) = 0 := by
      rw [multAtSpot_def, hsp]; rfl
    simp only [gapPairs_def, hb3, ↓reduceIte, hm1, hm2, repeatPair_zero, List.append_nil]
  have hg1 : gapPairs 0 [false, false, true, true] [c₁, c₂] 1 = repeatPair false true c₂ := by
    have hm1 : multAtSpot 0 [false, false, true, true] [c₁, c₂] (1, false) = 0 := by
      rw [multAtSpot_def, hsp]; rfl
    have hm2 : multAtSpot 0 [false, false, true, true] [c₁, c₂] (1, true) = c₂ := by
      rw [multAtSpot_def, hsp]; rfl
    simp only [gapPairs_def, hb1, Bool.true_eq_false, ↓reduceIte, hm1, hm2, repeatPair_zero,
      List.append_nil]
  rw [hg3, hb4, hb3, hg2, hb2, hb1, hg1]
  simp only [List.nil_append, List.cons_append, List.append_assoc]

private lemma pRPlusDWord_single_box {μ : YoungDiagram} (hd : durfeeRect 0 μ = 1)
    (hres : residualDiag 0 μ = ofRowLens [1] (List.pairwise_singleton _ 1).sortedGE) :
    pRPlusDWord 0 μ = [false, false, true, true] := by
  have hR_dur : (ofRowLens [1] (List.pairwise_singleton _ 1).sortedGE).durfee = 1 := by
    rw [← durfeeRect_zero]
    refine durfeeRect_zero_eq (fun i hi ↦ ?_) ?_
    · obtain rfl : i = 0 := by omega
      rw [← getD_rowLens, rowLens_ofRowLens_eq_self (by decide)]; decide
    · rw [← getD_rowLens, rowLens_ofRowLens_eq_self (by decide)]; decide
  have hR_pairs : frobeniusPairs (residualDiag 0 μ) = [(0, 0)] := by
    rw [hres, frobeniusPairs_eq_ofFn, hR_dur]
    have ha0 : (ofRowLens [1] (List.pairwise_singleton _ 1).sortedGE).frobeniusArm 0 = 0 := by
      rw [frobeniusArm_eq_rowLen_sub, ← getD_rowLens, rowLens_ofRowLens_eq_self (by decide)]; rfl
    have hl0 : (ofRowLens [1] (List.pairwise_singleton _ 1).sortedGE).frobeniusLeg 0 = 0 := by
      rw [frobeniusLeg_eq_colLen_sub]
      have hcol : (ofRowLens [1] (List.pairwise_singleton _ 1).sortedGE).colLen 0 = 1 := by
        rw [← length_rowLens, rowLens_ofRowLens_eq_self (by decide)]; rfl
      rw [hcol]
    simp [ha0, hl0]
  have hp' : pPrimeRWord 0 μ = [false, true] := by
    rw [pPrimeRWord_def, diagToBitString_def, frobeniusPairsToWord_def, hd, hR_pairs]
    simp [frobeniusPairsToWordAux_cons, frobeniusPairsToWordAux_nil]
  have hf : fStat 0 μ = 0 := by rw [← wordEps1_pPrimeRWord, hp']; simp
  have hpR : pRWord 0 μ = [false, true] := by
    rw [pRWord_def, hf, hp', wordE1Iter_zero]; rfl
  rw [pRPlusDWord_def, hpR]
  simp only [doubleZeroOne_cons_false_true, doubleZeroOne_nil]

private lemma wing_eq_single_d1 {μ : YoungDiagram} {c : ℕ} (hc : 0 < c)
    (hd : durfeeRect 0 μ = 1) (h0 : μ.rowLen 0 = c + 1) :
    wing 0 μ = ofRowLens [c] (List.pairwise_singleton _ c).sortedGE := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_wing, hd]
  have hrl := rowLens_ofRowLens_eq_self (w := [c]) (hw := (List.pairwise_singleton _ c).sortedGE)
    (by simp [hc])
  rcases i with _ | i
  · rw [ite_eq_left (by omega), h0, ← getD_rowLens, hrl]; rfl
  · rw [ite_eq_right (by omega), ← getD_rowLens, hrl]; rfl

private lemma psi2Wing_bot_of_strip {μ : YoungDiagram} (hd : durfeeRect 0 μ = 1)
    (hstrip : (stripRimHooks 2 (wing 0 μ)).2 = []) : psi2Wing 0 μ = ⊥ := by
  refine rowLen_injective (funext fun i ↦ ?_)
  rw [← getD_rowLens, psi2Wing_def, rowLens_psiEquiv_snd]
  dsimp only
  have hs' : (stripRimHooks (durfeeRect 0 μ + (0 : Fin 2).val + 1) (wing 0 μ)).2 = [] := by
    rw [hd, Fin.val_zero, add_zero]; exact hstrip
  rw [hs', List.reverse_nil, rowLen_bot]; rfl

private lemma legDiag_eq_of_d1 {μ : YoungDiagram} (hd : durfeeRect 0 μ = 1)
    (ls : List ℕ) (hls : ∀ p ∈ ls, 0 < p) (hsorted : ls.SortedGE)
    (hrows : ∀ i, μ.rowLen (1 + i) = ls.getD i 0) : (legDiag 0 μ).rowLens = ls := by
  let L := ofRowLens ls hsorted
  have hL : L.rowLens = ls := rowLens_ofRowLens_eq_self hls
  suffices legDiag 0 μ = L by rw [this, hL]
  ext ⟨r, c⟩
  rw [mem_cells, mem_cells, mem_legDiag, hd, mem_iff_lt_rowLen, mem_iff_lt_rowLen,
    ← getD_rowLens L r, hL, hrows r]

private lemma pRPlusDWord_bot_d1 {μ : YoungDiagram}
    (hd : durfeeRect 0 μ = 1) (hres : residualDiag 0 μ = ⊥) :
    pRPlusDWord 0 μ = [false, false] := by
  rw [pRPlusDWord_def, pRWord_def, pPrimeRWord_def, hd, hres, diagToBitString_bot,
    fStat_eq_durfeeRect_of_residualDiag_bot hres, hd]
  simp only [Fin.val_zero, add_zero]
  rw [show List.replicate 1 true ++ List.replicate 1 false = [true, false] from rfl]
  rw [show ([true, false] : List Bool) = List.replicate 1 true ++ List.replicate 1 false from rfl]
  rw [wordE1Iter_replicate_true_false 1]
  simp only [Option.getD_some, Nat.reduceMul, List.replicate_succ, List.replicate_zero,
    doubleZeroOne_cons_false_false, doubleZeroOne_cons_false_singleton]

private lemma chain3_ofWord {w₀ w₁ w₂ : List Bool}
    (hc₀ : IsCanonWord 0 w₀) (hc₁ : IsCanonWord 0 w₁) (hc₂ : IsCanonWord 0 w₂)
    (hf₀ : wordF1 w₀ = some w₁) (hf₁ : wordF1 w₁ = some w₂) (hφ : wordPhi1 w₂ = 0) :
    (kyotoCrystal 0).f sl2SimpleNode (ofWord 0 w₀ ((isCanonWord_iff 0 w₀).mp hc₀).1) =
      some (ofWord 0 w₁ ((isCanonWord_iff 0 w₁).mp hc₁).1) ∧
    (kyotoCrystal 0).f sl2SimpleNode (ofWord 0 w₁ ((isCanonWord_iff 0 w₁).mp hc₁).1) =
      some (ofWord 0 w₂ ((isCanonWord_iff 0 w₂).mp hc₂).1) ∧
    (kyotoCrystal 0).f sl2SimpleNode (ofWord 0 w₂ ((isCanonWord_iff 0 w₂).mp hc₂).1) = none := by
  refine ⟨crystal_f_ofWord_canon hc₀ hc₁ hf₀, crystal_f_ofWord_canon hc₁ hc₂ hf₁, ?_⟩
  rw [← (kyotoCrystal 0).φ_eq_zero_iff, kyotoCrystal_φ_ofWord]
  exact hφ

/-- Verification of the five degree-4 $\mathfrak{sl}_2$-components in $B(\Lambda_0)$ (§1, lines
313–359): checks the five partitions `(2, 2)`, `(1, 1, 1, 1)`, `(3, 1)`, `(2, 1, 1)`, `(4)` of `4`,
their `encodeWord 0`, `leftEnergy = 4`, `repDim ∈ {5, 3, 3, 1, 1}`, and the explicit $\tilde{f}_1$
chains in $B(\Lambda_0)$. -/
theorem witness_degree4_components :
    let μ1 := ofRowLensFin ![2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ2 := ofRowLensFin ![1, 1, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ3 := ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ4 := ofRowLensFin ![2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
    let μ5 := ofRowLensFin ![4] (Fin.antitone_iff_succ_le.mpr (by decide))
    -- 1. `encodeWord 0` values on the five partitions of 4
    encodeWord 0 μ1 = [false, false, false, false] ∧
    encodeWord 0 μ2 = [false, false, true, false, true, false, true, false] ∧
    encodeWord 0 μ3 = [false, false, true, false, false, true] ∧
    encodeWord 0 μ4 = [false, false, true, false, true, false, true, true] ∧
    encodeWord 0 μ5 = [false, false, true, true, false, true] ∧
    -- 2. Left energy `E_←^{Λ_0} = 4` and representation dimensions `5, 3, 3, 1, 1`
    leftEnergy (encodePath 0 μ1) = 4 ∧ repDim (encodePath 0 μ1) = 5 ∧
    leftEnergy (encodePath 0 μ2) = 4 ∧ repDim (encodePath 0 μ2) = 3 ∧
    leftEnergy (encodePath 0 μ3) = 4 ∧ repDim (encodePath 0 μ3) = 3 ∧
    leftEnergy (encodePath 0 μ4) = 4 ∧ repDim (encodePath 0 μ4) = 1 ∧
    leftEnergy (encodePath 0 μ5) = 4 ∧ repDim (encodePath 0 μ5) = 1 ∧
    -- 3. Explicit `f̃₁` chains in `B(Λ_0)` for the 5-node and two 3-node components
    (let p1_0 := encodePath 0 μ1
     let p1_1 := ofWord 0 [true, false, false, false] rfl
     let p1_2 := ofWord 0 [true, true, false, false] rfl
     let p1_3 := ofWord 0 [true, true, true, false] rfl
     let p1_4 := ofWord 0 [true, true, true, true] rfl
     (kyotoCrystal 0).f sl2SimpleNode p1_0 = some p1_1 ∧
     (kyotoCrystal 0).f sl2SimpleNode p1_1 = some p1_2 ∧
     (kyotoCrystal 0).f sl2SimpleNode p1_2 = some p1_3 ∧
     (kyotoCrystal 0).f sl2SimpleNode p1_3 = some p1_4 ∧
     (kyotoCrystal 0).f sl2SimpleNode p1_4 = none) ∧
    (let p2_0 := encodePath 0 μ2
     let p2_1 := ofWord 0 [true, false, true, false, true, false, true, false] rfl
     let p2_2 := ofWord 0 [true, false, true, false, true, false, true, true] rfl
     (kyotoCrystal 0).f sl2SimpleNode p2_0 = some p2_1 ∧
     (kyotoCrystal 0).f sl2SimpleNode p2_1 = some p2_2 ∧
     (kyotoCrystal 0).f sl2SimpleNode p2_2 = none) ∧
    (let p3_0 := encodePath 0 μ3
     let p3_1 := ofWord 0 [true, false, true, false, false, true] rfl
     let p3_2 := ofWord 0 [true, false, true, true, false, true] rfl
     (kyotoCrystal 0).f sl2SimpleNode p3_0 = some p3_1 ∧
     (kyotoCrystal 0).f sl2SimpleNode p3_1 = some p3_2 ∧
     (kyotoCrystal 0).f sl2SimpleNode p3_2 = none) ∧
    (kyotoCrystal 0).f sl2SimpleNode (encodePath 0 μ4) = none ∧
    (kyotoCrystal 0).f sl2SimpleNode (encodePath 0 μ5) = none := by
  dsimp only
  set μ1 := ofRowLensFin ![2, 2] (Fin.antitone_iff_succ_le.mpr (by decide))
  set μ2 := ofRowLensFin ![1, 1, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  set μ3 := ofRowLensFin ![3, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  set μ4 := ofRowLensFin ![2, 1, 1] (Fin.antitone_iff_succ_le.mpr (by decide))
  set μ5 := ofRowLensFin ![4] (Fin.antitone_iff_succ_le.mpr (by decide))
  have hc1 : μ1.card = 4 := by rw [card_ofRowLensFin]; decide
  have hc2 : μ2.card = 4 := by rw [card_ofRowLensFin]; decide
  have hc3 : μ3.card = 4 := by rw [card_ofRowLensFin]; decide
  have hc4 : μ4.card = 4 := by rw [card_ofRowLensFin]; decide
  have hc5 : μ5.card = 4 := by rw [card_ofRowLensFin]; decide
  have hr1 {i : ℕ} (hi : i < 2) : μ1.rowLen i = ![2, 2] ⟨i, hi⟩ :=
    rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  have hr2 {i : ℕ} (hi : i < 4) : μ2.rowLen i = ![1, 1, 1, 1] ⟨i, hi⟩ :=
    rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  have hr3 {i : ℕ} (hi : i < 2) : μ3.rowLen i = ![3, 1] ⟨i, hi⟩ :=
    rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  have hr4 {i : ℕ} (hi : i < 3) : μ4.rowLen i = ![2, 1, 1] ⟨i, hi⟩ :=
    rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  have hr5 {i : ℕ} (hi : i < 1) : μ5.rowLen i = ![4] ⟨i, hi⟩ :=
    rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  have hd1 : durfeeRect 0 μ1 = 2 :=
    durfeeRect_zero_eq (fun i hi ↦ by
      rw [hr1 hi]; rcases i with _ | i
      · exact Nat.zero_lt_succ 1
      · obtain rfl : i = 0 := by omega
        exact Nat.one_lt_two)
      (by rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]; decide)
  have hd2 : durfeeRect 0 μ2 = 1 :=
    durfeeRect_zero_eq (fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [hr2 (by decide)]; exact Nat.zero_lt_one) (by rw [hr2 (by decide)]; decide)
  have hd3 : durfeeRect 0 μ3 = 1 :=
    durfeeRect_zero_eq (fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [hr3 (by decide)]; exact Nat.zero_lt_succ 2) (by rw [hr3 (by decide)]; decide)
  have hd4 : durfeeRect 0 μ4 = 1 :=
    durfeeRect_zero_eq (fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [hr4 (by decide)]; exact Nat.zero_lt_two) (by rw [hr4 (by decide)]; decide)
  have hd5 : durfeeRect 0 μ5 = 1 :=
    durfeeRect_zero_eq (fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [hr5 (by decide)]; exact Nat.zero_lt_succ 3)
      (by rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]; decide)
  have hwing1 : wing 0 μ1 = ⊥ := rowLen_injective (funext fun i ↦ by
    rw [rowLen_wing, hd1, rowLen_bot]
    rcases lt_or_ge i 2 with hi | hi
    · rw [ite_eq_left hi, hr1 hi]
      rcases i with _ | i
      · rfl
      · obtain rfl : i = 0 := by omega
        rfl
    · rw [ite_eq_right (by omega)])
  have hwing2 : wing 0 μ2 = ⊥ := rowLen_injective (funext fun i ↦ by
    rw [rowLen_wing, hd2, rowLen_bot]
    rcases lt_or_ge i 1 with hi | hi
    · obtain rfl : i = 0 := by omega
      rw [ite_eq_left (by omega), hr2 (by decide)]; rfl
    · rw [ite_eq_right (by omega)])
  have hwing3 : wing 0 μ3 = ofRowLens [2] (List.pairwise_singleton _ 2).sortedGE :=
    wing_eq_single_d1 Nat.zero_lt_two hd3 (by rw [hr3 (by decide)]; rfl)
  have hwing4 : wing 0 μ4 = ofRowLens [1] (List.pairwise_singleton _ 1).sortedGE :=
    wing_eq_single_d1 Nat.zero_lt_one hd4 (by rw [hr4 (by decide)]; rfl)
  have hwing5 : wing 0 μ5 = ofRowLens [3] (List.pairwise_singleton _ 3).sortedGE :=
    wing_eq_single_d1 (Nat.zero_lt_succ 2) hd5 (by rw [hr5 (by decide)]; rfl)
  have hres1 : residualDiag 0 μ1 = ⊥ := by rw [residualDiag_def, hd1, hwing1, stripRimHooks_bot]
  have hpsi1 : psi2Wing 0 μ1 = ⊥ := rowLen_injective (funext fun i ↦ by
    rw [← getD_rowLens, psi2Wing_def, rowLens_psiEquiv_snd]
    dsimp only; rw [hd1, hwing1, stripRimHooks_bot, rowLen_bot]; rfl)
  have hres2 : residualDiag 0 μ2 = ⊥ := by rw [residualDiag_def, hd2, hwing2, stripRimHooks_bot]
  have hpsi2 : psi2Wing 0 μ2 = ⊥ := psi2Wing_bot_of_strip hd2 (by rw [hwing2, stripRimHooks_bot])
  have hres3 : residualDiag 0 μ3 = ⊥ := by
    rw [residualDiag_def, hd3, hwing3]; exact congrArg Prod.fst stripRimHooks_row_two
  have hpsi3 : (psi2Wing 0 μ3).rowLens = [2] := by
    rw [psi2Wing_def, rowLens_psiEquiv_snd]; dsimp only; rw [hd3, hwing3]
    exact congrArg (List.reverse ∘ Prod.snd) stripRimHooks_row_two
  have hres4 : residualDiag 0 μ4 = ofRowLens [1] (List.pairwise_singleton _ 1).sortedGE := by
    rw [residualDiag_def, hd4, hwing4]
    exact congrArg Prod.fst ((stripRimHooks_one_row (c := 1) (by decide)).1 le_rfl)
  have hpsi4 : psi2Wing 0 μ4 = ⊥ := psi2Wing_bot_of_strip hd4 (by
    rw [hwing4]; exact congrArg Prod.snd ((stripRimHooks_one_row (c := 1) (by decide)).1 le_rfl))
  have hres5 : residualDiag 0 μ5 = ofRowLens [1] (List.pairwise_singleton _ 1).sortedGE := by
    rw [residualDiag_def, hd5, hwing5]; exact congrArg Prod.fst stripRimHooks_row_three
  have hpsi5 : (psi2Wing 0 μ5).rowLens = [2] := by
    rw [psi2Wing_def, rowLens_psiEquiv_snd]; dsimp only; rw [hd5, hwing5]
    exact congrArg (List.reverse ∘ Prod.snd) stripRimHooks_row_three
  have hleg1 : legDiag 0 μ1 = ⊥ := rowLen_injective (funext fun i ↦ by
    rw [rowLen_bot, ← Nat.le_zero, ← not_lt, ← mem_iff_lt_rowLen, mem_legDiag, hd1,
      mem_iff_lt_rowLen, rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
    exact Nat.not_lt_zero _)
  have hleg2 : (legDiag 0 μ2).rowLens = [1, 1, 1] :=
    legDiag_eq_of_d1 hd2 [1, 1, 1] (by decide) (by decide) fun i ↦ by
      rcases lt_or_ge (1 + i) 4 with hi | hi
      · rw [hr2 hi]; rcases i with _ | _ | _ | i <;> [rfl; rfl; rfl; omega]
      · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ hi,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
  have hleg3 : (legDiag 0 μ3).rowLens = [1] :=
    legDiag_eq_of_d1 hd3 [1] (by decide) (by decide) fun i ↦ by
      rcases lt_or_ge (1 + i) 2 with hi | hi
      · rw [hr3 hi]
        obtain rfl : i = 0 := by omega
        rfl
      · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ hi,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
  have hleg4 : (legDiag 0 μ4).rowLens = [1, 1] :=
    legDiag_eq_of_d1 hd4 [1, 1] (by decide) (by decide) fun i ↦ by
      rcases lt_or_ge (1 + i) 3 with hi | hi
      · rw [hr4 hi]; rcases i with _ | _ | i <;> [rfl; rfl; omega]
      · rw [rowLen_ofRowLensFin_eq_zero_of_le _ _ hi,
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
  have hleg5 : legDiag 0 μ5 = ⊥ := rowLen_injective (funext fun i ↦ by
    rw [rowLen_bot, ← Nat.le_zero, ← not_lt, ← mem_iff_lt_rowLen, mem_legDiag, hd5,
      mem_iff_lt_rowLen, rowLen_ofRowLensFin_eq_zero_of_le _ _ (by omega)]
    exact Nat.not_lt_zero _)
  have hpRD1 : pRPlusDWord 0 μ1 = [false, false, false, false] := by
    rw [pRPlusDWord_def, pRWord_def, pPrimeRWord_def, hd1, hres1, diagToBitString_bot,
      fStat_eq_durfeeRect_of_residualDiag_bot hres1, hd1]
    simp only [Fin.val_zero, add_zero]
    rw [show List.replicate 2 true ++ List.replicate 2 false = [true, true, false, false] from rfl]
    rw [show ([true, true, false, false] : List Bool) =
      List.replicate 2 true ++ List.replicate 2 false from rfl]
    rw [wordE1Iter_replicate_true_false 2]
    simp only [Option.getD_some, Nat.reduceMul, List.replicate_succ, List.replicate_zero,
      doubleZeroOne_cons_false_false, doubleZeroOne_cons_false_singleton]
  have hm1 : multOfQ (2 * durfeeRect 0 μ1 + (0 : Fin 2).val) (insertData 0 μ1) = [0, 0, 0, 0] := by
    rw [hd1]; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [multOfQ_getElem _ _ hi, insertData_def, hpsi1, hleg1, rowMult_joinParts, rowMult_bot]
    simp only [multOfQ_length, Fin.val_zero] at hi
    interval_cases i <;> decide +revert
  have henc1 : encodeWord 0 μ1 = [false, false, false, false] := by
    rw [encodeWord_def, hpRD1, hd1, Fin.val_zero, add_zero]
    rw [hd1, Fin.val_zero, add_zero] at hm1
    rw [hm1, insertSpots_zero_four]
  have hm2 : multOfQ (2 * durfeeRect 0 μ2 + (0 : Fin 2).val) (insertData 0 μ2) = [3, 0] := by
    rw [hd2]; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [multOfQ_getElem _ _ hi, insertData_def, hpsi2, rowMult_joinParts, rowMult_bot, zero_add,
      rowMult_eq_count_rowLens, hleg2]
    simp only [multOfQ_length, Fin.val_zero] at hi
    interval_cases i <;> decide +revert
  have henc2 : encodeWord 0 μ2 = [false, false, true, false, true, false, true, false] := by
    rw [encodeWord_def, pRPlusDWord_bot_d1 hd2 hres2, hd2, Fin.val_zero, add_zero]
    rw [hd2, Fin.val_zero, add_zero] at hm2
    rw [hm2, insertSpots_two_aux 3 0]
    simp only [repeatPair_succ, repeatPair_zero, List.cons_append, List.nil_append]
  have hm3 : multOfQ (2 * durfeeRect 0 μ3 + (0 : Fin 2).val) (insertData 0 μ3) = [1, 1] := by
    rw [hd3]; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [multOfQ_getElem _ _ hi, insertData_def, rowMult_joinParts,
      rowMult_eq_count_rowLens, rowMult_eq_count_rowLens, hpsi3, hleg3]
    simp only [multOfQ_length, Fin.val_zero] at hi
    rcases i with _ | _ | i <;> [rfl; rfl; omega]
  have henc3 : encodeWord 0 μ3 = [false, false, true, false, false, true] := by
    rw [encodeWord_def, pRPlusDWord_bot_d1 hd3 hres3, hd3, Fin.val_zero, add_zero]
    rw [hd3, Fin.val_zero, add_zero] at hm3
    rw [hm3, insertSpots_two_aux 1 1]
    simp only [repeatPair_succ, repeatPair_zero, List.cons_append, List.nil_append]
  have hm4 : multOfQ (2 * durfeeRect 0 μ4 + (0 : Fin 2).val) (insertData 0 μ4) = [2, 0] := by
    rw [hd4]; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [multOfQ_getElem _ _ hi, insertData_def, hpsi4, rowMult_joinParts, rowMult_bot, zero_add,
      rowMult_eq_count_rowLens, hleg4]
    simp only [multOfQ_length, Fin.val_zero] at hi
    interval_cases i <;> decide +revert
  have henc4 : encodeWord 0 μ4 = [false, false, true, false, true, false, true, true] := by
    rw [encodeWord_def, pRPlusDWord_single_box hd4 hres4, hd4, Fin.val_zero, add_zero]
    rw [hd4, Fin.val_zero, add_zero] at hm4
    rw [hm4, insertSpots_four_aux 2 0]
    simp only [repeatPair_succ, repeatPair_zero, List.cons_append, List.nil_append]
  have hm5 : multOfQ (2 * durfeeRect 0 μ5 + (0 : Fin 2).val) (insertData 0 μ5) = [0, 1] := by
    rw [hd5]; refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    rw [multOfQ_getElem _ _ hi, insertData_def, hleg5, rowMult_joinParts, rowMult_bot, add_zero,
      rowMult_eq_count_rowLens, hpsi5]
    simp only [multOfQ_length, Fin.val_zero] at hi
    interval_cases i <;> decide +revert
  have henc5 : encodeWord 0 μ5 = [false, false, true, true, false, true] := by
    rw [encodeWord_def, pRPlusDWord_single_box hd5 hres5, hd5, Fin.val_zero, add_zero]
    rw [hd5, Fin.val_zero, add_zero] at hm5
    rw [hm5, insertSpots_four_aux 0 1]
    simp only [repeatPair_succ, repeatPair_zero, List.cons_append, List.nil_append]
  have hrep1 : repDim (encodePath 0 μ1) = 5 := by rw [encodePath_def, repDim_ofWord, henc1]; simp
  have hrep2 : repDim (encodePath 0 μ2) = 3 := by rw [encodePath_def, repDim_ofWord, henc2]; simp
  have hrep3 : repDim (encodePath 0 μ3) = 3 := by rw [encodePath_def, repDim_ofWord, henc3]; simp
  have hrep4 : repDim (encodePath 0 μ4) = 1 := by rw [encodePath_def, repDim_ofWord, henc4]; simp
  have hrep5 : repDim (encodePath 0 μ5) = 1 := by rw [encodePath_def, repDim_ofWord, henc5]; simp
  have hcan (w : List Bool) (h1 : w.length % 2 = 0) (h2 : ¬ ([false, true] <+: w)) :
      IsCanonWord 0 w := (isCanonWord_iff 0 w).mpr ⟨h1, h2⟩
  refine ⟨henc1, henc2, henc3, henc4, henc5,
    by rw [leftEnergy_encodePath, hc1], hrep1,
    by rw [leftEnergy_encodePath, hc2], hrep2,
    by rw [leftEnergy_encodePath, hc3], hrep3,
    by rw [leftEnergy_encodePath, hc4], hrep4,
    by rw [leftEnergy_encodePath, hc5], hrep5, ?_, ?_, ?_, ?_, ?_⟩
  · have c0 : IsCanonWord 0 [false, false, false, false] := hcan _ rfl (by decide)
    have c1 : IsCanonWord 0 [true, false, false, false] := hcan _ rfl (by decide)
    have c2 : IsCanonWord 0 [true, true, false, false] := hcan _ rfl (by decide)
    have c3 : IsCanonWord 0 [true, true, true, false] := hcan _ rfl (by decide)
    have c4 : IsCanonWord 0 [true, true, true, true] := hcan _ rfl (by decide)
    rw [encodePath_def]; simp_rw [henc1]
    refine ⟨crystal_f_ofWord_canon c0 c1 (by simp [wordF1_cons_false]),
      crystal_f_ofWord_canon c1 c2 (by simp [wordF1_cons_false, wordF1_cons_true]),
      crystal_f_ofWord_canon c2 c3 (by simp [wordF1_cons_false, wordF1_cons_true]),
      crystal_f_ofWord_canon c3 c4 (by simp [wordF1_cons_false, wordF1_cons_true]), ?_⟩
    rw [← (kyotoCrystal 0).φ_eq_zero_iff, kyotoCrystal_φ_ofWord]; simp
  · rw [encodePath_def]; simp_rw [henc2]
    exact chain3_ofWord (hcan _ rfl (by decide)) (hcan _ rfl (by decide)) (hcan _ rfl (by decide))
      (by simp [wordF1_cons_false]) (by simp [wordF1_cons_false, wordF1_cons_true]) (by simp)
  · rw [encodePath_def]; simp_rw [henc3]
    exact chain3_ofWord (hcan _ rfl (by decide)) (hcan _ rfl (by decide)) (hcan _ rfl (by decide))
      (by simp [wordF1_cons_false]) (by simp [wordF1_cons_false, wordF1_cons_true]) (by simp)
  · rw [← (kyotoCrystal 0).φ_eq_zero_iff, encodePath_def, kyotoCrystal_φ_ofWord, henc4]; simp
  · rw [← (kyotoCrystal 0).φ_eq_zero_iff, encodePath_def, kyotoCrystal_φ_ofWord, henc5]; simp

end Papers.arxiv_2605_30806

