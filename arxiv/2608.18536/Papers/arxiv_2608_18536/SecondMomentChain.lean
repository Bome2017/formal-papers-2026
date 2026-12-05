module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, Elia Gorokhovsky, Jennifer
   Hritz, Jingtong Sun, "Good Stabilizer Codes from Shallow Clifford Circuits with Random
   Matchings", arXiv:2608.18536 (v1), https://arxiv.org/abs/2608.18536v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18536.ChainLumpability
public import Papers.arxiv_2608_18536.SingleClifford
public import Papers.arxiv_2608_18536.TwirlInvariance
public import Papers.arxiv_2608_18536.TwoBitKernel

import Mathlib.Tactic.Positivity

/-!
# Single-Layer Action of $M_{\mathrm{circ}, p_2}$ on $E_x$

This module proves that the random-matching second-moment operator $M_{\mathrm{circ}, p_2}$
acts on the invariant basis $\{E_x \mid x \in \{0, 1\}^n\}$ via the string Markov kernel
$Q_0(K_{p_2})$ (Section 2.2, lines 436–462) of Emile Anand, Elia Gorokhovsky, Jennifer Hritz, and
Jingtong Sun, *Good Stabilizer Codes from Shallow Clifford Circuits with Random Matchings*
(`arXiv:2608.18536v1`).

## Main declarations

* `Papers.arxiv_2608_18536.secondMomentOp_randomMatchingLayerDist_secondMomentBasis`:
  exact single-layer formula $M_{\mathrm{circ}, p_2}[E_x] = \sum_y Q_0(x, y) E_y$.

## Source correspondence

* `arxiv_ver.tex`, Section 2.2 (lines 436–462):
  `secondMomentOp_randomMatchingLayerDist_secondMomentBasis`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Matrix Finset MeasureTheory
open scoped ENNReal Kronecker

namespace Papers.arxiv_2608_18536

/-! ### 1. Twirl-Expectation Interchange and Pairwise Conjugation -/

private lemma multiTwirlOp_secondMomentOp_apply {n : ℕ}
    (H : Subgroup ProjectiveClifford1) [Fintype ↥H]
    {p : PMF (Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ)}
    (hp : ∀ U ∈ p.support, U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ)
    (M : Matrix ((Fin n → Fin 2) × (Fin n → Fin 2))
      ((Fin n → Fin 2) × (Fin n → Fin 2)) ℂ)
    (i j : (Fin n → Fin 2) × (Fin n → Fin 2)) :
    multiTwirlOp H (secondMomentOp p M) i j =
      ∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
        ((p U).toReal : ℂ) * multiTwirlOp H (conjPairMatrix U M) i j := by
  let V : (Fin n → ↥H) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    fun f ↦ Matrix.piKronecker fun k ↦ projCliffordRep (f k).1
  have hV_unit (f : Fin n → ↥H) : V f ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
    (IsCliffordSingle.piKronecker fun k ↦ isCliffordSingle_projCliffordRep (f k).1).1
  let C : ℝ := ∑ a : (Fin n → Fin 2) × (Fin n → Fin 2),
    ∑ b : (Fin n → Fin 2) × (Fin n → Fin 2), ‖M a b‖
  have hs_term (f : Fin n → ↥H) :
      Summable fun U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ ↦
        ((p U).toReal : ℂ) * conjPairMatrix (V f) (conjPairMatrix U M) i j := by
    refine summable_pmf_mul_bounded p
      (fun U ↦ conjPairMatrix (V f) (conjPairMatrix U M) i j) C fun U hU ↦ ?_
    rw [← conjPairMatrix_mul]
    exact norm_conjPairMatrix_le (Submonoid.mul_mem _ (hV_unit f) (hp U hU)) M i j
  have hterm (f : Fin n → ↥H) :
      conjPairMatrix (V f) (secondMomentOp p M) i j =
        ∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
          ((p U).toReal : ℂ) * conjPairMatrix (V f) (conjPairMatrix U M) i j := by
    have hM : secondMomentOp p M =
        Matrix.of fun a b ↦ ∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
          (((p U).toReal : ℂ) • conjPairMatrix U M) a b := by
      ext a b; simp [secondMomentOp_apply]
    rw [hM, conjPairMatrix_tsum _ (fun a b ↦ by
      simpa [Matrix.smul_apply, smul_eq_mul] using summable_secondMomentOp hp M a b)]
    refine tsum_congr fun U ↦ ?_
    simp only [conjPairMatrix_smul, Matrix.smul_apply, smul_eq_mul]
  rw [multiTwirlOp_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  change ((Fintype.card (Fin n → ↥H) : ℂ))⁻¹ *
      ∑ f : Fin n → ↥H, conjPairMatrix (V f) (secondMomentOp p M) i j = _
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum fun f _ ↦ hs_term f, ← tsum_mul_left]
  refine tsum_congr fun U ↦ ?_
  rw [multiTwirlOp_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  change ((Fintype.card (Fin n → ↥H) : ℂ))⁻¹ *
      ∑ f : Fin n → ↥H, ((p U).toReal : ℂ) * conjPairMatrix (V f) (conjPairMatrix U M) i j =
    ((p U).toReal : ℂ) * (((Fintype.card (Fin n → ↥H) : ℂ))⁻¹ *
      ∑ f : Fin n → ↥H, conjPairMatrix (V f) (conjPairMatrix U M) i j)
  rw [← Finset.mul_sum]; ring

private lemma cliffordConjIndex_matchingLayerMatrix_slot {n : ℕ} (hn : Even n)
    (σ : Equiv.Perm (Fin n)) {G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hG : ∀ k, IsClifford (G k)) (ν : Fin n → Fin 4) (k : Fin (n / 2)) (a : Fin 2) :
    cliffordConjIndex (matchingLayerMatrix hn σ G) ν (σ (slotPairEquiv hn (k, a))) =
      cliffordConjIndex (G k) (fun a' ↦ ν (σ (slotPairEquiv hn (k, a')))) a := by
  let νp : Fin (n / 2) → Fin 2 → Fin 4 := fun k a ↦ ν (σ (slotPairEquiv hn (k, a)))
  let μ' : Fin n → Fin 4 := fun i ↦
    let ka := ((slotPairEquiv hn).trans σ).symm i
    cliffordConjIndex (G ka.1) (νp ka.1) ka.2
  have hμ'_eq (k₀ : Fin (n / 2)) (a₀ : Fin 2) :
      μ' (σ (slotPairEquiv hn (k₀, a₀))) = cliffordConjIndex (G k₀) (νp k₀) a₀ := by
    have hinv : ((slotPairEquiv hn).trans σ).symm (σ (slotPairEquiv hn (k₀, a₀))) = (k₀, a₀) :=
      ((slotPairEquiv hn).trans σ).symm_apply_apply (k₀, a₀)
    change cliffordConjIndex (G (((slotPairEquiv hn).trans σ).symm
        (σ (slotPairEquiv hn (k₀, a₀)))).1)
      (νp (((slotPairEquiv hn).trans σ).symm (σ (slotPairEquiv hn (k₀, a₀)))).1)
      (((slotPairEquiv hn).trans σ).symm (σ (slotPairEquiv hn (k₀, a₀)))).2 = _
    rw [hinv]
  have hbool : ∃ b : Bool,
      (∏ j : Fin (n / 2), if cliffordConjSign (G j) (νp j) then (-1 : ℂ) else 1) =
        if b then (-1 : ℂ) else 1 := by
    classical
    refine Finset.prod_induction
      (fun j ↦ if cliffordConjSign (G j) (νp j) then (-1 : ℂ) else 1)
      (fun c ↦ ∃ b : Bool, c = if b then (-1 : ℂ) else 1) ?_ ⟨false, by simp⟩
      fun j _ ↦ ⟨cliffordConjSign (G j) (νp j), rfl⟩
    rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩; exact ⟨xor b₁ b₂, by cases b₁ <;> cases b₂ <;> simp⟩
  obtain ⟨b, hb⟩ := hbool
  have hconj :
      matchingLayerMatrix hn σ G * pauliString ν * (matchingLayerMatrix hn σ G)ᴴ =
        (if b then (-1 : ℂ) else 1) • pauliString μ' := by
    rw [matchingLayerMatrix_conj_pauliString]
    ext x y
    simp only [matchingLayerMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm :
        (∏ j : Fin (n / 2), (G j * pauliString (νp j) * (G j)ᴴ)
            ((pairTupleEquiv hn σ).symm x j) ((pairTupleEquiv hn σ).symm y j)) =
        (if b then (-1 : ℂ) else 1) *
          ∏ j : Fin (n / 2), pauliString (cliffordConjIndex (G j) (νp j))
            ((pairTupleEquiv hn σ).symm x j) ((pairTupleEquiv hn σ).symm y j) := by
      simp_rw [(hG _).conj_pauliString, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, hb]
    rw [hterm]; congr 1
    have hP := congr_fun₂ (pauliString_eq_matchingLayerMatrix hn σ μ') x y
    simp only [matchingLayerMatrix_apply] at hP
    rw [hP]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    congr 1; funext a'; exact (hμ'_eq j a').symm
  rw [((isClifford_matchingLayerMatrix hn σ hG).cliffordConj_eq_of_eq hconj).2, hμ'_eq]

private lemma slotPairEquiv_zero_eq' {n : ℕ} (hn : Even n) (k : Fin (n / 2)) :
    slotPairEquiv hn (k, 0) = pairFirstIdx k := by
  ext; simp [slotPairEquiv_zero, pairFirstIdx_val]

private lemma slotPairEquiv_one_eq' {n : ℕ} (hn : Even n) (k : Fin (n / 2)) :
    slotPairEquiv hn (k, 1) = pairSecondIdx k := by
  ext; simp [slotPairEquiv_one, pairSecondIdx_val]

private lemma pauliBinarySupport_cliffordConjIndex_matchingLayerMatrix_iff {n : ℕ} (hn : Even n)
    (σ : Equiv.Perm (Fin n)) {G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ}
    (hG : ∀ k, IsClifford (G k)) (ν : Fin n → Fin 4) (y : Fin n → Bool) :
    pauliBinarySupport (cliffordConjIndex (matchingLayerMatrix hn σ G) ν) = y ↔
      ∀ k : Fin (n / 2),
        pauliBinarySupport
            (cliffordConjIndex (G k) (fun a ↦ ν (σ (slotPairEquiv hn (k, a))))) =
          twoBitToFin2 (y (σ (pairFirstIdx k)), y (σ (pairSecondIdx k))) := by
  constructor
  · intro h k
    ext a
    have ha := congrFun h (σ (slotPairEquiv hn (k, a)))
    rw [pauliBinarySupport_apply, cliffordConjIndex_matchingLayerMatrix_slot hn σ hG] at ha
    rw [pauliBinarySupport_apply, ha]
    fin_cases a
    · simp [slotPairEquiv_zero_eq']
    · simp [slotPairEquiv_one_eq']
  · intro h
    ext i
    let e := (slotPairEquiv hn).trans σ
    have he : σ (slotPairEquiv hn (e.symm i)) = i := e.apply_symm_apply i
    have hk := congrFun (h (e.symm i).1) (e.symm i).2
    rw [pauliBinarySupport_apply, ← cliffordConjIndex_matchingLayerMatrix_slot hn σ hG,
      Prod.mk.eta, he] at hk
    rw [pauliBinarySupport_apply, hk]
    rcases (by simp only [Fin.ext_iff]; omega :
        (e.symm i).2 = 0 ∨ (e.symm i).2 = 1) with h0 | h1
    · have hp0 : e.symm i = ((e.symm i).1, 0) := Prod.ext rfl h0
      have hi0 : σ (pairFirstIdx (e.symm i).1) = i := by
        rw [← slotPairEquiv_zero_eq' hn, ← hp0]; exact he
      simp [h0, hi0]
    · have hp1 : e.symm i = ((e.symm i).1, 1) := Prod.ext rfl h1
      have hi1 : σ (pairSecondIdx (e.symm i).1) = i := by
        rw [← slotPairEquiv_one_eq' hn, ← hp1]; exact he
      simp [h1, hi1]

private def pauliPairSupportEquiv {n : ℕ} (hn : Even n) (σ : Equiv.Perm (Fin n))
    (x : Fin n → Bool) :
    {ν : Fin n → Fin 4 // pauliBinarySupport ν = x} ≃
      ((k : Fin (n / 2)) →
        {μ : Fin 2 → Fin 4 //
          pauliBinarySupport μ =
            twoBitToFin2 (x (σ (pairFirstIdx k)), x (σ (pairSecondIdx k)))}) where
  toFun ν k :=
    ⟨fun a ↦ ν.1 (σ (slotPairEquiv hn (k, a))), by
      ext a; have h := congrFun ν.2 (σ (slotPairEquiv hn (k, a)))
      simp only [pauliBinarySupport_apply] at h ⊢
      rw [h]; fin_cases a <;> simp [slotPairEquiv_zero_eq', slotPairEquiv_one_eq']⟩
  invFun g :=
    ⟨fun i ↦
      let ka := ((slotPairEquiv hn).trans σ).symm i
      (g ka.1).1 ka.2, by
      ext i
      let e := (slotPairEquiv hn).trans σ
      have he : σ (slotPairEquiv hn (e.symm i)) = i := e.apply_symm_apply i
      have hk := congrFun (g (e.symm i).1).2 (e.symm i).2
      simp only [pauliBinarySupport_apply] at hk ⊢
      rw [hk]
      rcases (by simp only [Fin.ext_iff]; omega :
          (e.symm i).2 = 0 ∨ (e.symm i).2 = 1) with h0 | h1
      · have hp0 : e.symm i = ((e.symm i).1, 0) := Prod.ext rfl h0
        have hi0 : σ (pairFirstIdx (e.symm i).1) = i := by
          rw [← slotPairEquiv_zero_eq' hn, ← hp0]; exact he
        simp [h0, hi0]
      · have hp1 : e.symm i = ((e.symm i).1, 1) := Prod.ext rfl h1
        have hi1 : σ (pairSecondIdx (e.symm i).1) = i := by
          rw [← slotPairEquiv_one_eq' hn, ← hp1]; exact he
        simp [h1, hi1]⟩
  left_inv ν := Subtype.ext <| funext fun i ↦ by
    dsimp only
    let e := (slotPairEquiv hn).trans σ
    have he : σ (slotPairEquiv hn (e.symm i)) = i := e.apply_symm_apply i
    exact congrArg ν.1 he
  right_inv g := funext fun k ↦ Subtype.ext <| funext fun a ↦ by
    dsimp only
    let e := (slotPairEquiv hn).trans σ
    have hinv : e.symm (σ (slotPairEquiv hn (k, a))) = (k, a) := e.symm_apply_apply (k, a)
    change (g (e.symm (σ (slotPairEquiv hn (k, a)))).1).1
        (e.symm (σ (slotPairEquiv hn (k, a)))).2 = (g k).1 a
    rw [hinv]

/-! ### 2. Action of $M_{\mathrm{circ}, p_2}$ and $M_{U_T}$ on $E_x$ via $Q_0$ -/

/-- **One-step reduction to $Q_0$ on $\{E_x\}$ (`arxiv_ver.tex`, lines 436–462)**:
for any distribution $p_2$ satisfying `UniversalityConditions`, the random-matching second moment
operator acts on $E_x$ by
$M_{\mathrm{circ}, p_2}[E_x] = \sum_{y \in \{0,1\}^n} Q_0(K_{p_2}; x, y) E_y$. -/
theorem secondMomentOp_randomMatchingLayerDist_secondMomentBasis
    {n : ℕ} (hn : Even n) {p₂ : PMF (Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)}
    (hp₂ : UniversalityConditions p₂) (x : Fin n → Bool) :
    secondMomentOp (randomMatchingLayerDist hn p₂) (secondMomentBasis x) =
      ∑ y : Fin n → Bool,
        (stringChainKernel (twoBitKernelFromDist p₂) x y : ℂ) • secondMomentBasis y := by
  obtain ⟨H, hH_trans, hH_left, -⟩ := hp₂.bi_invariant
  let : Fintype ↥H := Fintype.ofFinite _
  let K := twoBitKernelFromDist p₂
  have hlayer : ∀ U ∈ (randomMatchingLayerDist hn p₂).support,
      U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := fun U hU ↦
    (isClifford_of_mem_randomMatchingLayerDist_support hn hp₂.supp_clifford hU).1
  have hG_supp : ∀ G ∈ (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).support,
      ∀ k : Fin (n / 2), IsClifford (G k) := by
    intro G hG k
    rw [pmfFinPi_mem_support_iff] at hG
    exact hp₂.supp_clifford (G k) (hG k)
  let V : (Fin n → ↥H) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    fun f ↦ Matrix.piKronecker fun k ↦ projCliffordRep (f k).1
  have hV_unit (f : Fin n → ↥H) : V f ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
    (IsCliffordSingle.piKronecker fun k ↦ isCliffordSingle_projCliffordRep (f k).1).1
  let C : ℝ := ∑ a : (Fin n → Fin 2) × (Fin n → Fin 2),
    ∑ b : (Fin n → Fin 2) × (Fin n → Fin 2), ‖secondMomentBasis x a b‖
  have htwirl_bd : ∀ U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
      U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ →
      ∀ i j, ‖multiTwirlOp H (conjPairMatrix U (secondMomentBasis x)) i j‖ ≤ C := by
    intro U hU i j
    rw [multiTwirlOp_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, norm_mul,
      norm_inv, Complex.norm_natCast]
    have hcard_pos : (0 : ℝ) < Fintype.card (Fin n → ↥H) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ ⟨1, H.one_mem⟩⟩)
    calc
      (Fintype.card (Fin n → ↥H) : ℝ)⁻¹ *
          ‖∑ f : Fin n → ↥H,
            conjPairMatrix (V f) (conjPairMatrix U (secondMomentBasis x)) i j‖
        ≤ (Fintype.card (Fin n → ↥H) : ℝ)⁻¹ *
            ∑ f : Fin n → ↥H,
              ‖conjPairMatrix (V f) (conjPairMatrix U (secondMomentBasis x)) i j‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (Fintype.card (Fin n → ↥H) : ℝ)⁻¹ * ∑ _f : Fin n → ↥H, C := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ ?_) (by positivity)
          rw [← conjPairMatrix_mul]
          exact norm_conjPairMatrix_le (Submonoid.mul_mem _ (hV_unit f) hU) _ i j
      _ = C := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard_pos.ne', one_mul]
  have htwirl_clifford (U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (hU : IsClifford U) :
      multiTwirlOp H (conjPairMatrix U (secondMomentBasis x)) =
        ((3 : ℂ) ^ bitStringWeight x)⁻¹ •
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x),
            ∑ y : Fin n → Bool,
              (if pauliBinarySupport (cliffordConjIndex U ν) = y then (1 : ℂ) else 0) •
                secondMomentBasis y := by
    rw [secondMomentBasis_def, conjPairMatrix_smul, conjPairMatrix_sum, multiTwirlOp_smul,
      multiTwirlOp_sum]
    congr 1
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [conjPairMatrix_pauliPairTensor_of_isClifford hU ν,
      multiTwirlOp_pauliPairTensor H hH_trans]
    simp
  ext i j
  rw [← multiTwirlOp_secondMomentOp_randomMatchingLayerDist hn hp₂ H hH_left (secondMomentBasis x),
    multiTwirlOp_secondMomentOp_apply H hlayer (secondMomentBasis x) i j]
  rw [randomMatchingLayerDist_def]
  have hbind_outer := tsum_pmf_bind_bounded (PMF.uniformFintype (Equiv.Perm (Fin n)))
    (fun σ ↦ (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ))
    (fun U ↦ multiTwirlOp H (conjPairMatrix U (secondMomentBasis x)) i j) C
    fun σ _ U hU ↦ by
      rw [PMF.mem_support_map_iff] at hU
      rcases hU with ⟨G, hG, rfl⟩
      exact htwirl_bd _ (isClifford_matchingLayerMatrix hn σ (hG_supp G hG)).1 i j
  rw [hbind_outer, tsum_fintype]
  have hperm_step (σ : Equiv.Perm (Fin n)) :
      ((PMF.uniformFintype (Equiv.Perm (Fin n)) σ).toReal : ℂ) *
          ∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
            ((((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map
                (matchingLayerMatrix hn σ)) U).toReal : ℂ) *
              multiTwirlOp H (conjPairMatrix U (secondMomentBasis x)) i j =
        (n.factorial : ℂ)⁻¹ *
          ∑ y : Fin n → Bool,
            (stringChainCondProb K σ x y : ℂ) * secondMomentBasis y i j := by
    have hmap_inner :
        (∑' U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ,
          ((((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map
              (matchingLayerMatrix hn σ)) U).toReal : ℂ) *
            multiTwirlOp H (conjPairMatrix U (secondMomentBasis x)) i j) =
        ∑' G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
          ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G).toReal : ℂ) *
            multiTwirlOp H
              (conjPairMatrix (matchingLayerMatrix hn σ G) (secondMomentBasis x)) i j := by
      have hmap : (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).map (matchingLayerMatrix hn σ) =
          (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂)).bind
            fun G ↦ PMF.pure (matchingLayerMatrix hn σ G) := rfl
      rw [hmap]
      have hb := tsum_pmf_bind_bounded (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂))
        (fun G ↦ PMF.pure (matchingLayerMatrix hn σ G))
        (fun U ↦ multiTwirlOp H (conjPairMatrix U (secondMomentBasis x)) i j) C
        fun G hG U hU ↦ by
          rw [PMF.mem_support_pure_iff] at hU; subst hU
          exact htwirl_bd _ (isClifford_matchingLayerMatrix hn σ (hG_supp G hG)).1 i j
      refine hb.trans (tsum_congr fun G ↦ ?_)
      rw [tsum_eq_single (matchingLayerMatrix hn σ G)
        (fun U hU ↦ by simp [PMF.pure_apply, hU])]
      simp
    have hcoeff_sum (ν : Fin n → Fin 4) (y : Fin n → Bool) :
        Summable fun G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ ↦
          ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G).toReal : ℂ) *
            ((if pauliBinarySupport
                (cliffordConjIndex (matchingLayerMatrix hn σ G) ν) = y
              then (1 : ℂ) else 0) * secondMomentBasis y i j) :=
      summable_pmf_mul_bounded (pmfFinPi fun _ : Fin (n / 2) ↦ p₂)
        (fun G ↦ (if pauliBinarySupport
            (cliffordConjIndex (matchingLayerMatrix hn σ G) ν) = y
          then (1 : ℂ) else 0) * secondMomentBasis y i j)
        ‖secondMomentBasis y i j‖ fun _ _ ↦ by
          rw [norm_mul]; split_ifs <;> simp
    have hterm_G :
        (∑' G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
          ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G).toReal : ℂ) *
            multiTwirlOp H
              (conjPairMatrix (matchingLayerMatrix hn σ G) (secondMomentBasis x)) i j) =
        ∑' G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
          ((3 : ℂ) ^ bitStringWeight x)⁻¹ *
            ∑ ν ∈ Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x),
              ∑ y : Fin n → Bool,
                ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G).toReal : ℂ) *
                  ((if pauliBinarySupport
                      (cliffordConjIndex (matchingLayerMatrix hn σ G) ν) = y
                    then (1 : ℂ) else 0) * secondMomentBasis y i j) := by
      refine tsum_congr fun G ↦ ?_
      by_cases hG : G ∈ (pmfFinPi fun _ : Fin (n / 2) ↦ p₂).support
      · rw [htwirl_clifford _ (isClifford_matchingLayerMatrix hn σ (hG_supp G hG))]
        simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        ring
      · have h0 : pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G = 0 := by
          simpa [PMF.mem_support_iff] using hG
        simp [h0]
    have hs_inner (ν : Fin n → Fin 4) :
        Summable fun G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ ↦
          ∑ y : Fin n → Bool,
            ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G).toReal : ℂ) *
              ((if pauliBinarySupport
                  (cliffordConjIndex (matchingLayerMatrix hn σ G) ν) = y
                then (1 : ℂ) else 0) * secondMomentBasis y i j) :=
      summable_sum fun y _ ↦ hcoeff_sum ν y
    have hprob_real (y : Fin n → Bool) :
        ((3 : ℂ) ^ bitStringWeight x)⁻¹ *
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x),
            (∑' G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
              ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G).toReal : ℂ) *
                (if pauliBinarySupport
                    (cliffordConjIndex (matchingLayerMatrix hn σ G) ν) = y
                  then (1 : ℂ) else 0)) =
          (stringChainCondProb K σ x y : ℂ) := by
      have hreal_part (ν : Fin n → Fin 4) :
          (∑' G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
            ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G).toReal : ℂ) *
              (if pauliBinarySupport
                  (cliffordConjIndex (matchingLayerMatrix hn σ G) ν) = y
                then (1 : ℂ) else 0)) =
          ((∏ k : Fin (n / 2),
              ∑' U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
                if pauliBinarySupport
                    (cliffordConjIndex U (fun a ↦ ν (σ (slotPairEquiv hn (k, a))))) =
                  twoBitToFin2 (y (σ (pairFirstIdx k)), y (σ (pairSecondIdx k)))
                then (p₂ U).toReal else 0 : ℝ) : ℂ) := by
        let g : (Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ) → ℝ := fun G ↦
          (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G).toReal *
            (if pauliBinarySupport
                (cliffordConjIndex (matchingLayerMatrix hn σ G) ν) = y
              then (1 : ℝ) else 0)
        have hg_sum : Summable g :=
          summable_pmf_mul_bounded_real (pmfFinPi fun _ : Fin (n / 2) ↦ p₂)
            (fun G ↦ if pauliBinarySupport
                (cliffordConjIndex (matchingLayerMatrix hn σ G) ν) = y
              then 1 else 0)
            1 fun _ _ ↦ by split_ifs <;> norm_num
        have hc :
            (∑' G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
              ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G).toReal : ℂ) *
                (if pauliBinarySupport
                    (cliffordConjIndex (matchingLayerMatrix hn σ G) ν) = y
                  then (1 : ℂ) else 0)) =
              ((∑' G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ, g G : ℝ) : ℂ) := by
          have hmap := (Complex.ofRealCLM.map_tsum hg_sum).symm
          refine (tsum_congr fun G ↦ ?_).trans hmap
          dsimp [g]; split_ifs <;> simp
        rw [hc]; congr 1
        have hG_ind :
            (∑' G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ, g G) =
            ∑' G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
              (pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G).toReal *
                ∏ k : Fin (n / 2),
                  (if pauliBinarySupport
                      (cliffordConjIndex (G k) (fun a ↦ ν (σ (slotPairEquiv hn (k, a))))) =
                    twoBitToFin2 (y (σ (pairFirstIdx k)), y (σ (pairSecondIdx k)))
                  then (1 : ℝ) else 0) := by
          refine tsum_congr fun G ↦ ?_
          by_cases hG : G ∈ (pmfFinPi fun _ : Fin (n / 2) ↦ p₂).support
          · have hiff := pauliBinarySupport_cliffordConjIndex_matchingLayerMatrix_iff
              hn σ (hG_supp G hG) ν y
            by_cases heq : pauliBinarySupport
                (cliffordConjIndex (matchingLayerMatrix hn σ G) ν) = y
            · have hall := hiff.mp heq
              simp [g, heq, hall]
            · have hnot : ¬ ∀ k : Fin (n / 2),
                  pauliBinarySupport (cliffordConjIndex (G k)
                    (fun a ↦ ν (σ (slotPairEquiv hn (k, a))))) =
                  twoBitToFin2 (y (σ (pairFirstIdx k)), y (σ (pairSecondIdx k))) :=
                fun hall ↦ heq (hiff.mpr hall)
              obtain ⟨k₀, hk₀⟩ := not_forall.mp hnot
              have hprod0 : (∏ k : Fin (n / 2),
                  if pauliBinarySupport (cliffordConjIndex (G k)
                      (fun a ↦ ν (σ (slotPairEquiv hn (k, a))))) =
                    twoBitToFin2 (y (σ (pairFirstIdx k)), y (σ (pairSecondIdx k)))
                  then (1 : ℝ) else 0) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀])
              simp [g, heq, hprod0]
          · have h0 : pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G = 0 := by
              simpa [PMF.mem_support_iff] using hG
            dsimp [g]; rw [h0]; simp
        let F : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ → ℝ := fun k U ↦
          if pauliBinarySupport
              (cliffordConjIndex U (fun a ↦ ν (σ (slotPairEquiv hn (k, a))))) =
            twoBitToFin2 (y (σ (pairFirstIdx k)), y (σ (pairSecondIdx k)))
          then 1 else 0
        rw [hG_ind, tsum_pmfFinPi_prod (m := n / 2) (fun _ ↦ p₂) F (fun _ ↦ 1)
          (fun _ _ _ ↦ by dsimp [F]; split_ifs <;> norm_num)]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        refine tsum_congr fun U ↦ ?_
        dsimp [F]; split_ifs <;> ring
      simp_rw [hreal_part]
      rw [show ((3 : ℂ) ^ bitStringWeight x)⁻¹ = (((3 : ℝ) ^ bitStringWeight x)⁻¹ : ℝ) by
          push_cast; rfl,
        ← Complex.ofReal_sum, ← Complex.ofReal_mul]
      congr 1
      let Fk : Fin (n / 2) → (Fin 2 → Fin 4) → ℝ := fun k μ ↦
        ∑' U : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
          if pauliBinarySupport (cliffordConjIndex U μ) =
            twoBitToFin2 (y (σ (pairFirstIdx k)), y (σ (pairSecondIdx k)))
          then (p₂ U).toReal else 0
      let Sx : Fin (n / 2) → Finset (Fin 2 → Fin 4) := fun k ↦
        Finset.univ.filter fun μ : Fin 2 → Fin 4 ↦
          pauliBinarySupport μ = twoBitToFin2 (x (σ (pairFirstIdx k)), x (σ (pairSecondIdx k)))
      have hsum_eq :
          (∑ ν ∈ Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x),
            ∏ k : Fin (n / 2), Fk k (fun a ↦ ν (σ (slotPairEquiv hn (k, a))))) =
          ∏ k : Fin (n / 2), ∑ μ ∈ Sx k, Fk k μ := by
        rw [← Finset.sum_coe_sort
          (Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x))]
        have hS (k : Fin (n / 2)) :
            ∑ μ ∈ Sx k, Fk k μ =
              ∑ μ : {μ : Fin 2 → Fin 4 //
                  pauliBinarySupport μ =
                    twoBitToFin2 (x (σ (pairFirstIdx k)), x (σ (pairSecondIdx k)))},
                Fk k μ.1 := by
          rw [← Finset.sum_coe_sort (Sx k)]
          exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun μ ↦ by simp [Sx]) _ _ fun _ ↦ rfl
        have hL :
            ∑ ν : ↥(Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x)),
              ∏ k : Fin (n / 2), Fk k (fun a ↦ ν.1 (σ (slotPairEquiv hn (k, a)))) =
            ∑ ν : {ν : Fin n → Fin 4 // pauliBinarySupport ν = x},
              ∏ k : Fin (n / 2), Fk k (fun a ↦ ν.1 (σ (slotPairEquiv hn (k, a)))) :=
          Fintype.sum_equiv (Equiv.subtypeEquivRight fun ν ↦ by simp) _ _ fun _ ↦ rfl
        rw [hL]
        simp_rw [hS, Fintype.prod_sum]
        exact Fintype.sum_equiv (pauliPairSupportEquiv hn σ x) _ _ fun _ ↦ rfl
      have hwt_inv : ((3 : ℝ) ^ bitStringWeight x)⁻¹ =
          ∏ k : Fin (n / 2),
            ((3 : ℝ) ^ twoBitWeight (x (σ (pairFirstIdx k)), x (σ (pairSecondIdx k))))⁻¹ := by
        rw [← sum_twoBitWeight_pairs hn σ x, ← Finset.prod_pow_eq_pow_sum, Finset.prod_inv_distrib]
      rw [hsum_eq, hwt_inv, ← Finset.prod_mul_distrib, stringChainCondProb_def]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rfl
    have hcard_perm : (PMF.uniformFintype (Equiv.Perm (Fin n)) σ).toReal = (n.factorial : ℝ)⁻¹ := by
      simp [PMF.uniformFintype_apply, ENNReal.toReal_inv, Fintype.card_perm, Fintype.card_fin]
    rw [hcard_perm, hmap_inner, hterm_G, tsum_mul_left,
      Summable.tsum_finsetSum fun ν _ ↦ hs_inner ν]
    simp_rw [Summable.tsum_finsetSum fun y _ ↦ hcoeff_sum _ y]
    rw [Finset.sum_comm, Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hpull :
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x),
          ∑' G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
            ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G).toReal : ℂ) *
              ((if pauliBinarySupport
                  (cliffordConjIndex (matchingLayerMatrix hn σ G) ν) = y
                then (1 : ℂ) else 0) * secondMomentBasis y i j)) =
        (∑ ν ∈ Finset.univ.filter (fun ν : Fin n → Fin 4 ↦ pauliBinarySupport ν = x),
          ∑' G : Fin (n / 2) → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ,
            ((pmfFinPi (fun _ : Fin (n / 2) ↦ p₂) G).toReal : ℂ) *
              (if pauliBinarySupport
                  (cliffordConjIndex (matchingLayerMatrix hn σ G) ν) = y
                then (1 : ℂ) else 0)) * secondMomentBasis y i j := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← tsum_mul_right]
      refine tsum_congr fun G ↦ ?_
      ring
    rw [hpull, ← mul_assoc, hprob_real y]
  simp_rw [hperm_step]
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.sum_mul, stringChainKernel_def, div_eq_mul_inv, mul_comm _ (n.factorial : ℝ)⁻¹,
    ← mul_assoc]
  push_cast
  rfl

end Papers.arxiv_2608_18536
