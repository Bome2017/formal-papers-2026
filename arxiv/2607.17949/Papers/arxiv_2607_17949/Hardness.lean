module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabel Fernandez Abad, Sophie Klumper,
   Guido Schäfer, "Beyond Stability: Improved Efficiency Guarantees for $α$-Stable Matchings",
   arXiv:2607.17949, https://arxiv.org/abs/2607.17949. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2607_17949.SMCT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2607_17949.HardnessSMT

/-!
# `NP`-Completeness of `Max-Weight-α-SMCT` (Theorem 2)

Formalization of **Theorem 2 (`thm:maxweight_NPhard`)** from Section 5 of *Beyond Stability:
Improved Efficiency Guarantees for $\alpha$-Stable Matchings* (`arXiv:2607.17949`,
`main.tex:581-624`), proved unconditionally under standard Lean axioms via polynomial-time
reduction from `Min-Cost-SMT` (`HardnessSMT.lean`).

## Main definitions

* `SMTToAlphaSMCT.canonicalNearOneAlpha`: canonical schedule $\alpha(n) = (2n-1)/(2n)$ lying in
  $((n-1)/n, 1)$ for every $n \ge 1$.

## Main results

* `maxWeightAlphaSMCTSchedule_npComplete`: **Theorem 2 (`thm:maxweight_NPhard`, schedule form)** —
  for every polynomial-time computable schedule $\alpha : \mathbb{N} \to \mathbb{Q}$ with
  $\alpha(n) \in ((n-1)/n, 1)$ for all $n \ge 1$, `Max-Weight-α-SMCT` is `NP`-complete.
* `maxWeightAlphaSMCTNearOne_npComplete`: **Theorem 2 (`thm:maxweight_NPhard`, near-one regime)** —
  `Max-Weight-α-SMCT` with $\alpha \in ((n-1)/n, 1)$ as part of the input is `NP`-complete.
* `maxWeightAlphaSMCT_npComplete`: **Theorem 2 (`thm:maxweight_NPhard`, general regime)** —
  general `Max-Weight-α-SMCT` ($\alpha \in (0, 1]$) is `NP`-complete.
* `nondegenerate_minCostSMT_witness`, `nondegenerate_maxWeightAlphaSMCTNearOne_witness`:
  unconditional $2 \times 2$ joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2607_17949

open Cslib.Complexity Finset Turing.MultiTapeTM ComputableInPolyTime

namespace SMTToAlphaSMCT

private def trivialData : SMCTData :=
  ⟨[[1]], [[1]]⟩

private theorem trivialData_isWellFormed : trivialData.IsWellFormed := by
  rw [SMCTData.isWellFormed_iff]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro row hrow
    simp only [trivialData, List.mem_singleton] at hrow
    subst hrow
    refine ⟨by decide, fun q hq => ?_⟩
    simp only [List.mem_singleton] at hq
    subst hq; norm_num
  · intro row hrow
    simp only [trivialData, List.mem_singleton] at hrow
    subst hrow
    refine ⟨by decide, fun q hq => ?_⟩
    simp only [List.mem_singleton] at hq
    subst hq; norm_num

private theorem trivialData_sw_eq
    (M : Fin trivialData.leftVal.length ≃. Fin trivialData.leftVal.length)
    (hperf : (trivialData.toPreferenceGraph trivialData_isWellFormed).IsPerfect M) :
    (trivialData.toPreferenceGraph trivialData_isWellFormed).socialWelfare M = 2 := by
  obtain ⟨σ, rfl⟩ := exists_perm_of_isPerfect hperf
  have hlen : trivialData.leftVal.length = 1 := rfl
  have hσ : σ = Equiv.refl _ := by
    ext i
    have hi : i.val < 1 := hlen ▸ i.isLt
    have hσi : (σ i).val < 1 := hlen ▸ (σ i).isLt
    omega
  subst hσ
  rw [(trivialData.toPreferenceGraph trivialData_isWellFormed).socialWelfare_eq_sum_left]
  trans ∑ i : Fin trivialData.leftVal.length,
      ((trivialData.vAt i.val i.val : ℝ) + (trivialData.wAt i.val i.val : ℝ))
  · refine Finset.sum_congr rfl fun i _ => ?_
    change (trivialData.toPreferenceGraph trivialData_isWellFormed).v i i +
      (trivialData.toPreferenceGraph trivialData_isWellFormed).w i i = _
    rw [trivialData.toPreferenceGraph_v, trivialData.toPreferenceGraph_w]
  · change ∑ i : Fin 1, ((trivialData.vAt i.val i.val : ℝ) + (trivialData.wAt i.val i.val : ℝ)) = 2
    rw [Fin.sum_univ_one, SMCTData.vAt_eq, SMCTData.wAt_eq]
    norm_num [trivialData]

private theorem trivialData_exists_alphaStable {α : ℝ} (hα : α ≤ 1) :
    ∃ M : Fin trivialData.leftVal.length ≃. Fin trivialData.leftVal.length,
      (trivialData.toPreferenceGraph trivialData_isWellFormed).IsAlphaStable α M ∧
      (trivialData.toPreferenceGraph trivialData_isWellFormed).socialWelfare M = 2 := by
  let G := trivialData.toPreferenceGraph trivialData_isWellFormed
  have hcomp := trivialData.toPreferenceGraph_isComplete trivialData_isWellFormed
  refine ⟨(Equiv.refl _).toPEquiv, ?_, ?_⟩
  · rw [G.isAlphaStable_iff]
    refine ⟨G.isMatching_iff.mpr fun i j _ => G.isComplete_iff.mp hcomp i j, fun i j hblk => ?_⟩
    obtain ⟨_, hlv, _⟩ := G.isAlphaBlocking_iff.mp hblk
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [trivialData] at this; omega)
    have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.isLt; simp [trivialData] at this; omega)
    subst hi hj
    have hMi : (Equiv.refl (Fin trivialData.leftVal.length)).toPEquiv ⟨0, by decide⟩ =
        some ⟨0, by decide⟩ := rfl
    rw [G.leftVal_of_eq_some hMi, trivialData.toPreferenceGraph_v trivialData_isWellFormed] at hlv
    have hv1 : (trivialData.vAt 0 0 : ℝ) = 1 := by
      rw [SMCTData.vAt_eq]; norm_num [trivialData]
    rw [hv1] at hlv
    linarith
  · refine trivialData_sw_eq _ ?_
    rw [G.isPerfect_iff]
    refine ⟨G.isMatching_iff.mpr fun i j _ => G.isComplete_iff.mp hcomp i j,
      fun _ => rfl, fun j => ?_⟩
    rw [Option.isSome_iff_exists]
    refine ⟨j, ?_⟩
    rw [← PEquiv.eq_some_iff]; rfl

/-- Construct the rational `SMCTData` from an `SMTData` via $v_{ij} = n + 1 - c_{ij}$ and
$w_{ji} = n + 1 - c_{ji}$ (`main.tex:591`). -/
private def smtToSMCTData (I : SMTData) : SMCTData :=
  let n := I.leftTier.length
  let vMat := (List.range n).map fun i =>
    (List.range n).map fun j => ((n + 1 - I.leftCost i j : ℕ) : ℚ)
  let wMat := (List.range n).map fun j =>
    (List.range n).map fun i => ((n + 1 - I.rightCost j i : ℕ) : ℚ)
  ⟨vMat, wMat⟩

private theorem smtToSMCTData_isWellFormed {I : SMTData} (hI : I.IsWellFormed) :
    (smtToSMCTData I).IsWellFormed := by
  have hn : 0 < I.leftTier.length := (SMTData.isWellFormed_iff.mp hI).1
  rw [SMCTData.isWellFormed_iff]
  simp only [smtToSMCTData, List.length_map, List.length_range, List.mem_map, List.mem_range]
  refine ⟨hn, trivial, ?_, ?_⟩
  · rintro _ ⟨i, hi, rfl⟩
    simp only [List.length_map, List.length_range, List.mem_map, List.mem_range, true_and]
    rintro _ ⟨j, hj, rfl⟩
    have hle := (I.leftCost_bounds hI hi hj).2
    have hpos : 0 < I.leftTier.length + 1 - I.leftCost i j := by omega
    exact_mod_cast hpos
  · rintro _ ⟨j, hj, rfl⟩
    simp only [List.length_map, List.length_range, List.mem_map, List.mem_range, true_and]
    rintro _ ⟨i, hi, rfl⟩
    have hle := (I.rightCost_bounds hI hj hi).2
    have hpos : 0 < I.leftTier.length + 1 - I.rightCost j i := by omega
    exact_mod_cast hpos

private theorem smtToSMCTData_vAt {I : SMTData} {i j : ℕ}
    (hi : i < I.leftTier.length) (hj : j < I.leftTier.length) :
    (smtToSMCTData I).vAt i j = ((I.leftTier.length + 1 - I.leftCost i j : ℕ) : ℚ) := by
  rw [SMCTData.vAt_eq]
  dsimp only [smtToSMCTData]
  have hi' : i < ((List.range I.leftTier.length).map fun i =>
      (List.range I.leftTier.length).map fun j =>
        ((I.leftTier.length + 1 - I.leftCost i j : ℕ) : ℚ)).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map, List.getElem_range]
  have hj' : j < ((List.range I.leftTier.length).map fun j =>
      ((I.leftTier.length + 1 - I.leftCost i j : ℕ) : ℚ)).length := by simp [hj]
  rw [List.getD_eq_getElem _ _ hj', List.getElem_map, List.getElem_range]

private theorem smtToSMCTData_wAt {I : SMTData} {j i : ℕ}
    (hj : j < I.leftTier.length) (hi : i < I.leftTier.length) :
    (smtToSMCTData I).wAt j i = ((I.leftTier.length + 1 - I.rightCost j i : ℕ) : ℚ) := by
  rw [SMCTData.wAt_eq]
  dsimp only [smtToSMCTData]
  have hj' : j < ((List.range I.leftTier.length).map fun j =>
      (List.range I.leftTier.length).map fun i =>
        ((I.leftTier.length + 1 - I.rightCost j i : ℕ) : ℚ)).length := by simp [hj]
  rw [List.getD_eq_getElem _ _ hj', List.getElem_map, List.getElem_range]
  have hi' : i < ((List.range I.leftTier.length).map fun i =>
      ((I.leftTier.length + 1 - I.rightCost j i : ℕ) : ℚ)).length := by simp [hi]
  rw [List.getD_eq_getElem _ _ hi', List.getElem_map, List.getElem_range]

private theorem smtToSMCTData_len (I : SMTData) :
    (smtToSMCTData I).leftVal.length = I.leftTier.length := by
  simp [smtToSMCTData]

private theorem computableInPolyTime_smtToSMCTData :
    ComputableInPolyTime smtToSMCTData encSMTData encSMCTData := by
  unfold smtToSMCTData
  have hn : ComputableInPolyTime (fun I : SMTData => I.leftTier.length) encSMTData encUnary :=
    (length (enc := encList encNat)).comp computableInPolyTime_smtData_leftTier
  have hrange := range.comp hn
  have hvMat : ComputableInPolyTime
      (fun I : SMTData =>
        (List.range I.leftTier.length).map fun i =>
          (List.range I.leftTier.length).map fun j =>
            ((I.leftTier.length + 1 - I.leftCost i j : ℕ) : ℚ))
      encSMTData (encList (encList encRat)) := by
    refine mapWithInput hrange ?_
    refine mapWithInput (hrange.comp (fst encSMTData encUnary)) ?_
    let encQ := encPair (encPair encSMTData encUnary) encUnary
    have hI' : ComputableInPolyTime (fun q : (SMTData × ℕ) × ℕ => q.1.1) encQ encSMTData :=
      (fst (encPair encSMTData encUnary) encUnary).fst'
    have hi' : ComputableInPolyTime (fun q : (SMTData × ℕ) × ℕ => q.1.2) encQ encUnary :=
      (fst (encPair encSMTData encUnary) encUnary).snd'
    have hj' : ComputableInPolyTime (fun q : (SMTData × ℕ) × ℕ => q.2) encQ encUnary :=
      snd (encPair encSMTData encUnary) encUnary
    have hn' := hn.comp hI'
    have hc := computableInPolyTime_leftCost hI' hi' hj'
    exact rat_natCast.comp (unary_to_binary.comp (unary_sub' (unary_add' hn' (const 1)) hc))
  have hwMat : ComputableInPolyTime
      (fun I : SMTData =>
        (List.range I.leftTier.length).map fun j =>
          (List.range I.leftTier.length).map fun i =>
            ((I.leftTier.length + 1 - I.rightCost j i : ℕ) : ℚ))
      encSMTData (encList (encList encRat)) := by
    refine mapWithInput hrange ?_
    refine mapWithInput (hrange.comp (fst encSMTData encUnary)) ?_
    let encQ := encPair (encPair encSMTData encUnary) encUnary
    have hI' : ComputableInPolyTime (fun q : (SMTData × ℕ) × ℕ => q.1.1) encQ encSMTData :=
      (fst (encPair encSMTData encUnary) encUnary).fst'
    have hj' : ComputableInPolyTime (fun q : (SMTData × ℕ) × ℕ => q.1.2) encQ encUnary :=
      (fst (encPair encSMTData encUnary) encUnary).snd'
    have hi' : ComputableInPolyTime (fun q : (SMTData × ℕ) × ℕ => q.2) encQ encUnary :=
      snd (encPair encSMTData encUnary) encUnary
    have hn' := hn.comp hI'
    have hc := computableInPolyTime_rightCost hI' hj' hi'
    exact rat_natCast.comp (unary_to_binary.comp (unary_sub' (unary_add' hn' (const 1)) hc))
  exact computableInPolyTime_smctData_mk hvMat hwMat

/-- Transport a partial bijection `L₁ ≃. R₁` across equivalences `eL : L₁ ≃ L₂`, `eR : R₁ ≃ R₂`. -/
private def mapPEquiv {A B : Type*} (e : A ≃ B) (M : A ≃. A) : B ≃. B where
  toFun b := (M (e.symm b)).map e
  invFun b := (M.symm (e.symm b)).map e
  inv a b := by
    simp only [Option.map_eq_some_iff]
    constructor
    · rintro ⟨a', h1, rfl⟩
      exact ⟨e.symm b, by rw [e.symm_apply_apply]; exact M.eq_some_iff.mp h1, e.apply_symm_apply b⟩
    · rintro ⟨b', h1, rfl⟩
      exact ⟨e.symm a, by rw [e.symm_apply_apply]; exact M.eq_some_iff.mpr h1, e.apply_symm_apply a⟩

/-- Core equivalence for `smtToSMCTData`: its `toPreferenceGraph` matches `I.toPreferenceGraph`
up to the canonical length equality `(smtToSMCTData I).leftVal.length = I.leftTier.length`. -/
private theorem smtToSMCTData_exists_iff {I : SMTData} (hI : I.IsWellFormed)
    {α : ℝ} (hα_lo : ((I.leftTier.length : ℝ) - 1) / (I.leftTier.length : ℝ) < α)
    (hα_hi : α < 1) (K : ℝ) :
    (∃ M : Fin (smtToSMCTData I).leftVal.length ≃. Fin (smtToSMCTData I).leftVal.length,
        ((smtToSMCTData I).toPreferenceGraph (smtToSMCTData_isWellFormed hI)).IsAlphaStable α M ∧
        2 * (I.leftTier.length : ℝ) * ((I.leftTier.length : ℝ) + 1) - K ≤
          ((smtToSMCTData I).toPreferenceGraph (smtToSMCTData_isWellFormed hI)).socialWelfare M) ↔
      (∃ σ : Equiv.Perm (Fin I.leftTier.length),
        I.IsStablePerm σ ∧ (I.matchingWeight σ : ℝ) ≤ K) := by
  have hlen : (smtToSMCTData I).leftVal.length = I.leftTier.length := smtToSMCTData_len I
  let e : Fin (smtToSMCTData I).leftVal.length ≃ Fin I.leftTier.length := finCongr hlen
  let G₁ := (smtToSMCTData I).toPreferenceGraph (smtToSMCTData_isWellFormed hI)
  let G₂ := I.toPreferenceGraph hI
  have hcomp₁ : G₁.IsComplete :=
    (smtToSMCTData I).toPreferenceGraph_isComplete (smtToSMCTData_isWellFormed hI)
  have hcomp₂ : G₂.IsComplete := I.toPreferenceGraph_isComplete hI
  have hG : ∀ (i j : Fin (smtToSMCTData I).leftVal.length),
      G₁.v i j = G₂.v (e i) (e j) ∧ G₁.w j i = G₂.w (e j) (e i) := by
    intro i j
    have hi : i.val < I.leftTier.length := hlen ▸ i.isLt
    have hj : j.val < I.leftTier.length := hlen ▸ j.isLt
    constructor
    · rw [SMCTData.toPreferenceGraph_v, smtToSMCTData_vAt hi hj, I.toPreferenceGraph_v hI]
      have hle : I.leftCost i.val j.val ≤ I.leftTier.length + 1 :=
        (I.leftCost_bounds hI hi hj).2.trans (Nat.le_succ _)
      have hev : (e i).val = i.val ∧ (e j).val = j.val := ⟨rfl, rfl⟩
      rw [hev.1, hev.2, Rat.cast_natCast, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
    · rw [SMCTData.toPreferenceGraph_w, smtToSMCTData_wAt hj hi, I.toPreferenceGraph_w hI]
      have hle : I.rightCost j.val i.val ≤ I.leftTier.length + 1 :=
        (I.rightCost_bounds hI hj hi).2.trans (Nat.le_succ _)
      have hev : (e i).val = i.val ∧ (e j).val = j.val := ⟨rfl, rfl⟩
      rw [hev.1, hev.2, Rat.cast_natCast, Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
  rw [← I.exists_alphaStable_ge_iff_exists_stable_le hI hα_lo hα_hi K]
  have hmap_apply : ∀ M i, mapPEquiv e M (e i) = (M i).map e := fun M i => by
    change (M (e.symm (e i))).map e = (M i).map e
    rw [e.symm_apply_apply]
  have hmap_symm : ∀ M j, (mapPEquiv e M).symm (e j) = (M.symm j).map e := fun M j => by
    change (M.symm (e.symm (e j))).map e = (M.symm j).map e
    rw [e.symm_apply_apply]
  have hleftVal : ∀ M i, G₂.leftVal (mapPEquiv e M) (e i) = G₁.leftVal M i := fun M i => by
    cases h : M i with
    | none =>
      rw [G₁.leftVal_of_eq_none h, G₂.leftVal_of_eq_none (by rw [hmap_apply, h]; rfl)]
    | some j =>
      rw [G₁.leftVal_of_eq_some h, G₂.leftVal_of_eq_some (by rw [hmap_apply, h]; rfl)]
      exact (hG i j).1.symm
  have hrightVal : ∀ M j, G₂.rightVal (mapPEquiv e M) (e j) = G₁.rightVal M j := fun M j => by
    cases h : M.symm j with
    | none =>
      rw [G₁.rightVal_of_eq_none h, G₂.rightVal_of_eq_none (by rw [hmap_symm, h]; rfl)]
    | some i =>
      rw [G₁.rightVal_of_eq_some h, G₂.rightVal_of_eq_some (by rw [hmap_symm, h]; rfl)]
      exact (hG i j).2.symm
  have hsw_eq : ∀ M, G₂.socialWelfare (mapPEquiv e M) = G₁.socialWelfare M := fun M => by
    rw [G₂.socialWelfare_eq_sum_left, G₁.socialWelfare_eq_sum_left]
    symm
    refine Finset.sum_bij (fun i _ => e i) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => e.injective h)
      (fun i _ => ⟨e.symm i, Finset.mem_univ _, e.apply_symm_apply i⟩) (fun i _ => ?_)
    rw [hmap_apply]
    cases h : M i with
    | none => rfl
    | some j => simp only [Option.map_some, (hG i j).1, (hG i j).2]
  have hmap_unmap : ∀ M, mapPEquiv e (mapPEquiv e.symm M) = M := fun M =>
    PEquiv.ext fun i => by
      change ((M (e.symm.symm (e.symm i))).map e.symm).map e = M i
      simp
  constructor
  · rintro ⟨M, hstab, hsw⟩
    refine ⟨mapPEquiv e M, ?_, hsw_eq M ▸ hsw⟩
    rw [G₂.isAlphaStable_iff]
    refine ⟨G₂.isMatching_iff.mpr fun i j _ => G₂.isComplete_iff.mp hcomp₂ i j, fun i j hblk => ?_⟩
    obtain ⟨_, hlv, hrv⟩ := G₂.isAlphaBlocking_iff.mp hblk
    refine (G₁.isAlphaStable_iff.mp hstab).2 (e.symm i) (e.symm j) ?_
    rw [G₁.isAlphaBlocking_iff]
    refine ⟨G₁.isComplete_iff.mp hcomp₁ _ _, ?_, ?_⟩
    · rw [← hleftVal M (e.symm i), e.apply_symm_apply, (hG (e.symm i) (e.symm j)).1,
        e.apply_symm_apply, e.apply_symm_apply]
      exact hlv
    · rw [← hrightVal M (e.symm j), e.apply_symm_apply, (hG (e.symm i) (e.symm j)).2,
        e.apply_symm_apply, e.apply_symm_apply]
      exact hrv
  · rintro ⟨M, hstab, hsw⟩
    refine ⟨mapPEquiv e.symm M, ?_, by rw [← hsw_eq, hmap_unmap]; exact hsw⟩
    rw [G₁.isAlphaStable_iff]
    refine ⟨G₁.isMatching_iff.mpr fun i j _ => G₁.isComplete_iff.mp hcomp₁ i j, fun i j hblk => ?_⟩
    obtain ⟨_, hlv, hrv⟩ := G₁.isAlphaBlocking_iff.mp hblk
    refine (G₂.isAlphaStable_iff.mp hstab).2 (e i) (e j) ?_
    rw [G₂.isAlphaBlocking_iff]
    refine ⟨G₂.isComplete_iff.mp hcomp₂ (e i) (e j), ?_, ?_⟩
    · rw [← hmap_unmap M, hleftVal (mapPEquiv e.symm M) i, ← (hG i j).1]
      exact hlv
    · rw [← hmap_unmap M, hrightVal (mapPEquiv e.symm M) j, ← (hG i j).2]
      exact hrv

/-- Polynomial-time reduction from `MinCostSMT` to `MaxWeightSMCTScheduleInstance`. -/
private def reduceSchedule (x : MinCostSMTInstance) : MaxWeightSMCTScheduleInstance :=
  if x.smt.wellFormedBool && decide ((0 : ℚ) < x.K) then
    let n := x.smt.leftTier.length
    if decide (x.K < ((2 * n : ℕ) : ℚ)) then ⟨trivialData, 3⟩
    else if decide (((2 * n * n : ℕ) : ℚ) ≤ x.K) then ⟨trivialData, 1⟩
    else ⟨smtToSMCTData x.smt, ((2 * n * (n + 1) : ℕ) : ℚ) - x.K⟩
  else ⟨trivialData, 3⟩

private theorem computableInPolyTime_reduceSchedule :
    ComputableInPolyTime reduceSchedule encMinCostSMTInstance encMaxWeightSMCTScheduleInstance := by
  unfold reduceSchedule
  have hsmt := computableInPolyTime_minCostSMT_smt
  have hK := computableInPolyTime_minCostSMT_K
  have hwf := computableInPolyTime_wellFormedBool.comp hsmt
  have hKpos := rat_lt' (const 0) hK
  have hn : ComputableInPolyTime (fun x : MinCostSMTInstance => x.smt.leftTier.length)
      encMinCostSMTInstance encUnary :=
    (length (enc := encList encNat)).comp (computableInPolyTime_smtData_leftTier.comp hsmt)
  have h2nQ : ComputableInPolyTime
      (fun x : MinCostSMTInstance => ((2 * x.smt.leftTier.length : ℕ) : ℚ))
      encMinCostSMTInstance encRat :=
    rat_natCast.comp (unary_to_binary.comp (unary_mul' (const 2) hn))
  have h2nnQ : ComputableInPolyTime
      (fun x : MinCostSMTInstance => ((2 * x.smt.leftTier.length * x.smt.leftTier.length : ℕ) : ℚ))
      encMinCostSMTInstance encRat :=
    rat_natCast.comp (unary_to_binary.comp (unary_mul' (unary_mul' (const 2) hn) hn))
  have h2nn1Q : ComputableInPolyTime
      (fun x : MinCostSMTInstance =>
        ((2 * x.smt.leftTier.length * (x.smt.leftTier.length + 1) : ℕ) : ℚ))
      encMinCostSMTInstance encRat :=
    rat_natCast.comp (unary_to_binary.comp
      (unary_mul' (unary_mul' (const 2) hn) (unary_add' hn (const 1))))
  have hmain := MaxWeightAlphaSMCTNP.computableInPolyTime_sched_mk
    (computableInPolyTime_smtToSMCTData.comp hsmt) (rat_sub' h2nn1Q hK)
  exact ite (bool_and' hwf hKpos)
    (ite (rat_lt' hK h2nQ) (const (⟨trivialData, 3⟩ : MaxWeightSMCTScheduleInstance))
      (ite (rat_le' h2nnQ hK) (const (⟨trivialData, 1⟩ : MaxWeightSMCTScheduleInstance)) hmain))
    (const (⟨trivialData, 3⟩ : MaxWeightSMCTScheduleInstance))

private theorem reduceSchedule_mem_iff {α : ℕ → ℚ}
    (hα : ∀ n : ℕ, 1 ≤ n → ((n : ℚ) - 1) / (n : ℚ) < α n ∧ α n < 1)
    (x : MinCostSMTInstance) :
    reduceSchedule x ∈ MaxWeightAlphaSMCTSchedule α ↔ x ∈ MinCostSMT := by
  have hα1 := hα 1 le_rfl
  have hα1_pos : (0 : ℝ) < (α 1 : ℝ) := by
    have : (0 : ℚ) < α 1 := by simpa using hα1.1
    exact_mod_cast this
  have hα1_le : (α 1 : ℝ) ≤ 1 := by exact_mod_cast hα1.2.le
  have hno : (⟨trivialData, 3⟩ : MaxWeightSMCTScheduleInstance) ∉ MaxWeightAlphaSMCTSchedule α := by
    rw [mem_MaxWeightAlphaSMCTSchedule_iff]
    rintro ⟨hd, _, M, hstab, hsw⟩
    have hperf := hstab.isPerfect_of_isComplete rfl (trivialData.toPreferenceGraph_isComplete hd)
      hα1_pos
    have heq := trivialData_sw_eq M hperf
    rw [heq] at hsw
    norm_num at hsw
  have hyes :
      (⟨trivialData, 1⟩ : MaxWeightSMCTScheduleInstance) ∈ MaxWeightAlphaSMCTSchedule α := by
    rw [mem_MaxWeightAlphaSMCTSchedule_iff]
    obtain ⟨M, hstab, hsw⟩ := trivialData_exists_alphaStable hα1_le
    refine ⟨trivialData_isWellFormed, by norm_num, M, hstab, ?_⟩
    rw [hsw]; norm_num
  unfold reduceSchedule
  split_ifs with hvalid
  · dsimp only
    split_ifs with hlt hge
    · have ⟨hwf, _⟩ : x.smt.IsWellFormed ∧ 0 < x.K := by
        simpa [Bool.and_eq_true, SMTData.wellFormedBool_eq_true_iff, decide_eq_true_eq] using hvalid
      rw [decide_eq_true_eq] at hlt
      simp only [hno, false_iff, mem_MinCostSMT_iff]
      rintro ⟨_, _, σ, _, hwt⟩
      have hmin : ((2 * x.smt.leftTier.length : ℕ) : ℚ) ≤ (x.smt.matchingWeight σ : ℚ) := by
        exact_mod_cast (x.smt.matchingWeight_bounds hwf σ).1
      linarith
    · have ⟨hwf, hKpos⟩ : x.smt.IsWellFormed ∧ 0 < x.K := by
        simpa [Bool.and_eq_true, SMTData.wellFormedBool_eq_true_iff, decide_eq_true_eq] using hvalid
      rw [decide_eq_true_eq] at hge
      simp only [hyes, true_iff, mem_MinCostSMT_iff]
      obtain ⟨σ, hσ⟩ := x.smt.exists_isStablePerm hwf
      refine ⟨hwf, hKpos, σ, hσ, ?_⟩
      have hmax : (x.smt.matchingWeight σ : ℚ) ≤
          ((2 * x.smt.leftTier.length * x.smt.leftTier.length : ℕ) : ℚ) := by
        exact_mod_cast (x.smt.matchingWeight_bounds hwf σ).2
      linarith
    · have ⟨hwf, hKpos⟩ : x.smt.IsWellFormed ∧ 0 < x.K := by
        simpa [Bool.and_eq_true, SMTData.wellFormedBool_eq_true_iff, decide_eq_true_eq] using hvalid
      set n := x.smt.leftTier.length
      have hn : 1 ≤ n := (SMTData.isWellFormed_iff.mp hwf).1
      have hK_lt : x.K < ((2 * n * n : ℕ) : ℚ) := by
        rw [decide_eq_true_eq, not_le] at hge; exact hge
      have hω_pos : (0 : ℚ) < ((2 * n * (n + 1) : ℕ) : ℚ) - x.K := by
        have h1 : ((2 * n * n : ℕ) : ℚ) < ((2 * n * (n + 1) : ℕ) : ℚ) := by
          have : 2 * n * n < 2 * n * (n + 1) := by nlinarith
          exact_mod_cast this
        linarith
      have hαn := hα n hn
      have hα_lo : ((n : ℝ) - 1) / (n : ℝ) < (α n : ℝ) := by
        simpa using (Rat.cast_lt (K := ℝ)).mpr hαn.1
      have hα_hi : (α n : ℝ) < 1 := by exact_mod_cast hαn.2
      have heq_main := smtToSMCTData_exists_iff hwf hα_lo hα_hi (x.K : ℝ)
      have hlen_eq : (smtToSMCTData x.smt).leftVal.length = n := smtToSMCTData_len x.smt
      have hα_eq : (α (smtToSMCTData x.smt).leftVal.length : ℝ) = (α n : ℝ) :=
        congrArg (fun k => (α k : ℝ)) hlen_eq
      have hcast_ω : ((((2 * n * (n + 1) : ℕ) : ℚ) - x.K : ℚ) : ℝ) =
          2 * (n : ℝ) * ((n : ℝ) + 1) - (x.K : ℝ) := by
        push_cast; ring
      rw [mem_MaxWeightAlphaSMCTSchedule_iff, mem_MinCostSMT_iff]
      constructor
      · rintro ⟨_, _, M, hstab, hsw⟩
        dsimp only at hstab hsw
        rw [hα_eq] at hstab
        rw [hcast_ω] at hsw
        obtain ⟨σ, hσ, hwtR⟩ := heq_main.mp ⟨M, hstab, hsw⟩
        exact ⟨hwf, hKpos, σ, hσ, by exact_mod_cast hwtR⟩
      · rintro ⟨_, _, σ, hσ, hwtQ⟩
        obtain ⟨M, hstab, hsw⟩ := heq_main.mpr ⟨σ, hσ, by exact_mod_cast hwtQ⟩
        refine ⟨smtToSMCTData_isWellFormed hwf, hω_pos, M, ?_, ?_⟩
        · dsimp only; rwa [hα_eq]
        · dsimp only; rwa [hcast_ω]
  · simp only [hno, false_iff, mem_MinCostSMT_iff]
    rintro ⟨hwf, hKpos, _⟩
    have : (x.smt.wellFormedBool && decide ((0 : ℚ) < x.K)) = true := by
      simp [SMTData.wellFormedBool_eq_true_iff, hwf, hKpos]
    exact hvalid this

/-- Canonical near-one schedule $\alpha(n) = (2n - 1) / (2n) \in ((n-1)/n, 1)$ for all $n \ge 1$. -/
def canonicalNearOneAlpha (n : ℕ) : ℚ :=
  ((2 * n - 1 : ℕ) : ℚ) / ((2 * n : ℕ) : ℚ)

theorem canonicalNearOneAlpha_mem_Ioo {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℚ) - 1) / (n : ℚ) < canonicalNearOneAlpha n ∧ canonicalNearOneAlpha n < 1 := by
  unfold canonicalNearOneAlpha
  have h1 : 1 ≤ 2 * n := by omega
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
  have hsub : ((2 * n - 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by
    rw [Nat.cast_sub h1]; push_cast; ring
  have h2n : ((2 * n : ℕ) : ℚ) = 2 * (n : ℚ) := by push_cast; ring
  rw [hsub, h2n]
  constructor
  · rw [div_lt_div_iff₀ hn_pos (by linarith)]
    nlinarith
  · rw [div_lt_one (by linarith)]
    linarith

theorem computableInPolyTime_canonicalNearOneAlpha :
    ComputableInPolyTime canonicalNearOneAlpha encUnary encRat := by
  unfold canonicalNearOneAlpha
  have h2n : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary :=
    unary_mul' (const 2) id'
  exact rat_div' (rat_natCast.comp (unary_to_binary.comp (unary_sub' h2n (const 1))))
    (rat_natCast.comp (unary_to_binary.comp h2n))

/-- Polynomial-time reduction from `MinCostSMT` to `MaxWeightAlphaSMCTInstance` using
`canonicalNearOneAlpha`. -/
private def reduceAlpha (x : MinCostSMTInstance) : MaxWeightAlphaSMCTInstance :=
  let y := reduceSchedule x
  ⟨y.data, canonicalNearOneAlpha y.data.leftVal.length, y.omega⟩

private theorem computableInPolyTime_reduceAlpha :
    ComputableInPolyTime reduceAlpha encMinCostSMTInstance encMaxWeightAlphaSMCTInstance := by
  unfold reduceAlpha
  have hd := MaxWeightAlphaSMCTNP.computableInPolyTime_sched_data.comp
    computableInPolyTime_reduceSchedule
  have hω := MaxWeightAlphaSMCTNP.computableInPolyTime_sched_omega.comp
    computableInPolyTime_reduceSchedule
  have hn := (length (enc := encList encRat)).comp (computableInPolyTime_smctData_leftVal.comp hd)
  exact MaxWeightAlphaSMCTNP.computableInPolyTime_inst_mk hd
    (computableInPolyTime_canonicalNearOneAlpha.comp hn) hω

end SMTToAlphaSMCT

/-- **Theorem 2 (`thm:maxweight_NPhard`, schedule form, `main.tex:581-583`)**: for every
polynomial-time computable schedule $\alpha : \mathbb{N} \to \mathbb{Q}$ satisfying
$\alpha(n) \in ((n-1)/n, 1)$ for all $n \ge 1$, `Max-Weight-α-SMCT` is `NP`-complete. -/
theorem maxWeightAlphaSMCTSchedule_npComplete {α : ℕ → ℚ}
    (hα_comp : ComputableInPolyTime α encUnary encRat)
    (hα : ∀ n : ℕ, 1 ≤ n → ((n : ℚ) - 1) / (n : ℚ) < α n ∧ α n < 1) :
    NPComplete encMaxWeightSMCTScheduleInstance (MaxWeightAlphaSMCTSchedule α) := by
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 < α n := fun n hn => by
    have hnQ : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have h0 : (0 : ℚ) ≤ ((n : ℚ) - 1) / (n : ℚ) := div_nonneg (by linarith) (by linarith)
    exact lt_of_le_of_lt h0 (hα n hn).1
  refine ⟨maxWeightAlphaSMCTSchedule_mem_NP hα_comp hpos, ?_⟩
  exact MinCostSMT_npHard.trans ⟨SMTToAlphaSMCT.reduceSchedule,
    SMTToAlphaSMCT.computableInPolyTime_reduceSchedule,
    fun x => (SMTToAlphaSMCT.reduceSchedule_mem_iff hα x).symm⟩

/-- **Theorem 2 (`thm:maxweight_NPhard`, near-one regime, `main.tex:581-583`)**:
`Max-Weight-α-SMCT` with $\alpha \in ((n-1)/n, 1)$ is `NP`-complete. -/
theorem maxWeightAlphaSMCTNearOne_npComplete :
    NPComplete encMaxWeightAlphaSMCTInstance MaxWeightAlphaSMCTNearOne := by
  refine ⟨maxWeightAlphaSMCTNearOne_mem_NP, ?_⟩
  refine MinCostSMT_npHard.trans ⟨SMTToAlphaSMCT.reduceAlpha,
    SMTToAlphaSMCT.computableInPolyTime_reduceAlpha, fun x => ?_⟩
  rw [← SMTToAlphaSMCT.reduceSchedule_mem_iff
    (fun _ hn => SMTToAlphaSMCT.canonicalNearOneAlpha_mem_Ioo hn) x]
  rw [mem_MaxWeightAlphaSMCTSchedule_iff, mem_MaxWeightAlphaSMCTNearOne_iff]
  unfold SMTToAlphaSMCT.reduceAlpha
  dsimp only
  constructor
  · rintro ⟨hd, hω, M, hstab, hsw⟩
    have hn : 1 ≤ (SMTToAlphaSMCT.reduceSchedule x).data.leftVal.length :=
      (SMCTData.isWellFormed_iff.mp hd).1
    have ⟨hlo, hhi⟩ := SMTToAlphaSMCT.canonicalNearOneAlpha_mem_Ioo hn
    exact ⟨hd, hlo, hhi, hω, M, hstab, hsw⟩
  · rintro ⟨hd, _, _, hω, M, hstab, hsw⟩
    exact ⟨hd, hω, M, hstab, hsw⟩

/-- **Theorem 2 (`thm:maxweight_NPhard`, general $\alpha \in (0, 1]$, `main.tex:574-583`)**:
general `Max-Weight-α-SMCT` is `NP`-complete. -/
theorem maxWeightAlphaSMCT_npComplete :
    NPComplete encMaxWeightAlphaSMCTInstance MaxWeightAlphaSMCT := by
  refine ⟨maxWeightAlphaSMCT_mem_NP, ?_⟩
  refine MinCostSMT_npHard.trans ⟨SMTToAlphaSMCT.reduceAlpha,
    SMTToAlphaSMCT.computableInPolyTime_reduceAlpha, fun x => ?_⟩
  rw [← SMTToAlphaSMCT.reduceSchedule_mem_iff
    (fun _ hn => SMTToAlphaSMCT.canonicalNearOneAlpha_mem_Ioo hn) x]
  rw [mem_MaxWeightAlphaSMCTSchedule_iff, mem_MaxWeightAlphaSMCT_iff]
  unfold SMTToAlphaSMCT.reduceAlpha
  dsimp only
  constructor
  · rintro ⟨hd, hω, M, hstab, hsw⟩
    have hn : 1 ≤ (SMTToAlphaSMCT.reduceSchedule x).data.leftVal.length :=
      (SMCTData.isWellFormed_iff.mp hd).1
    have ⟨hlo, hhi⟩ := SMTToAlphaSMCT.canonicalNearOneAlpha_mem_Ioo hn
    have hα0 : 0 < SMTToAlphaSMCT.canonicalNearOneAlpha
        (SMTToAlphaSMCT.reduceSchedule x).data.leftVal.length := by
      have hnQ : (1 : ℚ) ≤ ((SMTToAlphaSMCT.reduceSchedule x).data.leftVal.length : ℚ) := by
        exact_mod_cast hn
      have h0 : (0 : ℚ) ≤
          (((SMTToAlphaSMCT.reduceSchedule x).data.leftVal.length : ℚ) - 1) /
            ((SMTToAlphaSMCT.reduceSchedule x).data.leftVal.length : ℚ) :=
        div_nonneg (by linarith) (by linarith)
      exact lt_of_le_of_lt h0 hlo
    exact ⟨hd, hα0, hhi.le, hω, M, hstab, hsw⟩
  · rintro ⟨hd, _, _, hω, M, hstab, hsw⟩
    exact ⟨hd, hω, M, hstab, hsw⟩

/-! ### Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate $2 \times 2$ well-formed SMT instance with ties and distinct tiers inhabiting
`MinCostSMT` (`n = 2`, weight `5 ≤ 5`). -/
theorem nondegenerate_minCostSMT_witness :
    ∃ x : MinCostSMTInstance, x.smt.leftTier.length = 2 ∧ x ∈ MinCostSMT := by
  let I : SMTData := ⟨[[0, 0], [0, 1]], [[0, 1], [1, 0]]⟩
  refine ⟨⟨I, 5⟩, rfl, ?_⟩
  rw [mem_MinCostSMT_iff]
  have hwf : I.IsWellFormed := by
    rw [SMTData.isWellFormed_iff]
    exact ⟨by decide, by decide, by decide, by decide⟩
  refine ⟨hwf, by norm_num, Equiv.refl _, ?_, ?_⟩
  · rw [I.isStablePerm_iff_tier hwf]
    intro i j ⟨hl, hr⟩
    rw [SMTData.leftTierAt_eq, SMTData.leftTierAt_eq] at hl
    rw [SMTData.rightTierAt_eq, SMTData.rightTierAt_eq] at hr
    fin_cases i <;> fin_cases j <;> simp [I] at hl hr
  · rw [SMTData.matchingWeight_eq_sum]
    have h00l : I.leftCost 0 0 = 1 := by rw [SMTData.leftCost_eq, SMTData.leftTierAt_eq]; decide
    have h00r : I.rightCost 0 0 = 1 := by rw [SMTData.rightCost_eq, SMTData.rightTierAt_eq]; decide
    have h11l : I.leftCost 1 1 = 2 := by rw [SMTData.leftCost_eq, SMTData.leftTierAt_eq]; decide
    have h11r : I.rightCost 1 1 = 1 := by rw [SMTData.rightCost_eq, SMTData.rightTierAt_eq]; decide
    have hsum : ∑ i : Fin I.leftTier.length,
        (I.leftCost i.val (Equiv.refl _ i).val + I.rightCost (Equiv.refl _ i).val i.val) = 5 := by
      change ∑ i : Fin 2, (I.leftCost i.val i.val + I.rightCost i.val i.val) = 5
      rw [Fin.sum_univ_two]
      simp [h00l, h00r, h11l, h11r]
    rw [hsum]
    norm_num

/-- Non-degenerate $2 \times 2$ instance inhabiting `MaxWeightAlphaSMCTNearOne` with
$\alpha = 3/4 \in (1/2, 1)$ and $\omega = 7$. -/
theorem nondegenerate_maxWeightAlphaSMCTNearOne_witness :
    ∃ x : MaxWeightAlphaSMCTInstance,
      x.data.leftVal.length = 2 ∧ x ∈ MaxWeightAlphaSMCTNearOne := by
  let d : SMCTData := ⟨[[2, 2], [2, 1]], [[2, 1], [1, 2]]⟩
  refine ⟨⟨d, 3 / 4, 7⟩, rfl, ?_⟩
  rw [mem_MaxWeightAlphaSMCTNearOne_iff]
  have hd : d.IsWellFormed := by
    rw [SMCTData.isWellFormed_iff]
    refine ⟨by decide, by decide, ?_, ?_⟩
    · intro row hrow
      simp only [d, List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl <;> refine ⟨by decide, fun q hq => ?_⟩ <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
          rcases hq with rfl | rfl <;> norm_num)
    · intro row hrow
      simp only [d, List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl <;> refine ⟨by decide, fun q hq => ?_⟩ <;>
        (simp only [List.mem_cons, List.not_mem_nil, or_false] at hq;
          rcases hq with rfl | rfl <;> norm_num)
  let G := d.toPreferenceGraph hd
  have hcomp := d.toPreferenceGraph_isComplete hd
  refine ⟨hd, by norm_num [d], by norm_num, by norm_num, (Equiv.refl _).toPEquiv, ?_, ?_⟩
  · rw [G.isAlphaStable_iff]
    refine ⟨G.isMatching_iff.mpr fun i j _ => G.isComplete_iff.mp hcomp i j, fun i j hblk => ?_⟩
    obtain ⟨_, hlv, hrv⟩ := G.isAlphaBlocking_iff.mp hblk
    have hMi : (Equiv.refl (Fin d.leftVal.length)).toPEquiv i = some i := rfl
    have hMj : (Equiv.refl (Fin d.leftVal.length)).toPEquiv.symm j = some j := by
      rw [← PEquiv.eq_some_iff]; rfl
    rw [G.leftVal_of_eq_some hMi, d.toPreferenceGraph_v hd, d.toPreferenceGraph_v hd] at hlv
    rw [G.rightVal_of_eq_some hMj, d.toPreferenceGraph_w hd, d.toPreferenceGraph_w hd] at hrv
    have hi : i.val = 0 ∨ i.val = 1 := by have := i.isLt; simp [d] at this; omega
    have hj : j.val = 0 ∨ j.val = 1 := by have := j.isLt; simp [d] at this; omega
    rcases hi with hi0 | hi1 <;> rcases hj with hj0 | hj1
    · simp only [hi0, hj0, SMCTData.vAt_eq] at hlv; norm_num [d] at hlv
    · simp only [hi0, hj1, SMCTData.vAt_eq] at hlv; norm_num [d] at hlv
    · simp only [hi1, hj0, SMCTData.wAt_eq] at hrv; norm_num [d] at hrv
    · simp only [hi1, hj1, SMCTData.vAt_eq] at hlv; norm_num [d] at hlv
  · rw [G.socialWelfare_eq_sum_left]
    calc
      (((⟨d, 3 / 4, 7⟩ : MaxWeightAlphaSMCTInstance).omega : ℚ) : ℝ) = 7 := by norm_num
      _ ≤ ∑ i : Fin d.leftVal.length, ((d.vAt i.val i.val : ℝ) + (d.wAt i.val i.val : ℝ)) := by
        change (7 : ℝ) ≤ ∑ i : Fin 2, ((d.vAt i.val i.val : ℝ) + (d.wAt i.val i.val : ℝ))
        rw [Fin.sum_univ_two]
        simp only [SMCTData.vAt_eq, SMCTData.wAt_eq]
        norm_num [d]
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change _ = G.v i i + G.w i i
        rw [d.toPreferenceGraph_v hd, d.toPreferenceGraph_w hd]

end Papers.arxiv_2607_17949
