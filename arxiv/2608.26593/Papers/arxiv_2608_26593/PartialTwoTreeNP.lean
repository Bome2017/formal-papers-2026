module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soura Sena Das, Sagnik Sen, "On identifying
   codes on oriented graphs", arXiv:2608.26593 (v1), https://arxiv.org/abs/2608.26593v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_26593.PartialTwoTree

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PlanarGraph
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\mathrm{NP}$ Membership for Partial $2$-Tree Recognition

This module defines the partial $2$-tree decision language `partialTwoTreeFinGraphLanguage` over
`SimpleGraph.encodeFinGraph`, provides concrete yes- and no-witnesses ($K_3$ and $K_4$), and
proves `partialTwoTreeFinGraphLanguage_inNP` via polynomial-time verification of chordal supergraphs
and bounded-forward-degree perfect elimination orderings.

## Main declarations

- `partialTwoTreeFinGraphLanguage`, `partialTwoTreeFinGraphLanguage_def`,
  `mem_partialTwoTreeFinGraphLanguage_iff`.
- `k3FinGraph_mem_partialTwoTreeFinGraphLanguage`,
  `k4FinGraph_not_mem_partialTwoTreeFinGraphLanguage`,
  `exists_mem_and_not_mem_partialTwoTreeFinGraphLanguage`.
- `partialTwoTreeFinGraphLanguage_inNP`.

## Source correspondence

- `IsIDCode_v5__1_.tex`: Section 1 (lines 217--219), $\mathrm{NP}$
  membership of partial $2$-tree $\mathcal{F}$-\textsc{Id-Code}.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_26593

open Computability Finset Function

/-! ### Section 1: Partial $2$-Tree Language and Non-Vacuity Witnesses -/

/-- The canonical partial $2$-tree (`HasTreewidthLe 2`) decision language over
`SimpleGraph.FinGraph`. -/
def partialTwoTreeFinGraphLanguage : Set SimpleGraph.FinGraph :=
  {I | I.2.HasTreewidthLe 2}

/-- Definitional unfolding of `partialTwoTreeFinGraphLanguage`. -/
lemma partialTwoTreeFinGraphLanguage_def :
    partialTwoTreeFinGraphLanguage = {I : SimpleGraph.FinGraph | I.2.HasTreewidthLe 2} := rfl

/-- Membership characterization for `partialTwoTreeFinGraphLanguage`. -/
@[simp, grind =] theorem mem_partialTwoTreeFinGraphLanguage_iff {I : SimpleGraph.FinGraph} :
    I ∈ partialTwoTreeFinGraphLanguage ↔ I.2.HasTreewidthLe 2 := Iff.rfl

/-- Positive witness: $K_3 = \langle 3, \top \rangle$ belongs to
`partialTwoTreeFinGraphLanguage`. -/
theorem k3FinGraph_mem_partialTwoTreeFinGraphLanguage :
    (⟨3, ⊤⟩ : SimpleGraph.FinGraph) ∈ partialTwoTreeFinGraphLanguage := by
  rw [mem_partialTwoTreeFinGraphLanguage_iff]
  simpa [Nat.card_fin] using (⊤ : SimpleGraph (Fin 3)).hasTreewidthLe_natCard_sub_one

/-- Negative witness: $K_4 = \langle 4, \top \rangle$ does not belong to
`partialTwoTreeFinGraphLanguage`. -/
theorem k4FinGraph_not_mem_partialTwoTreeFinGraphLanguage :
    (⟨4, ⊤⟩ : SimpleGraph.FinGraph) ∉ partialTwoTreeFinGraphLanguage := by
  rw [mem_partialTwoTreeFinGraphLanguage_iff, ← SimpleGraph.completeGraph_eq_top,
    ← SimpleGraph.treewidth_le_iff, SimpleGraph.treewidth_completeGraph_fin_four]
  omega

/-- Non-vacuity of `partialTwoTreeFinGraphLanguage`: both yes- and no-instances exist. -/
theorem exists_mem_and_not_mem_partialTwoTreeFinGraphLanguage :
    ∃ I₁ I₂ : SimpleGraph.FinGraph,
      I₁ ∈ partialTwoTreeFinGraphLanguage ∧ I₂ ∉ partialTwoTreeFinGraphLanguage :=
  ⟨⟨3, ⊤⟩, ⟨4, ⊤⟩, k3FinGraph_mem_partialTwoTreeFinGraphLanguage,
    k4FinGraph_not_mem_partialTwoTreeFinGraphLanguage⟩

/-! ### Section 2: Polynomial-Time Witness Verification for `HasTreewidthLe 2` -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

private lemma encodeFinGraph_getD_eq (I : SimpleGraph.FinGraph) (u v : Fin I.1) :
    (SimpleGraph.encodeFinGraph I).getD (u.1 * I.1 + v.1) false =
      (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj u v)) := by
  classical
  rw [SimpleGraph.encodeFinGraph_def]
  let f : Fin I.1 → List Bool := fun a ↦
    (List.finRange I.1).map fun b ↦ (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj a b))
  have hrow : ∀ (xs : List (Fin I.1)) (idx : ℕ) (hidx : idx < xs.length),
      (xs.flatMap f).getD (idx * I.1 + v.1) false =
        (let _ := Classical.decRel I.2.Adj; decide (I.2.Adj (xs[idx]'hidx) v)) := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons a tl ih =>
      intro idx hidx
      have hlenf : (f a).length = I.1 := by simp [f]
      cases idx with
      | zero =>
        simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlenf]; exact v.2),
          ← List.getD_eq_getElem?_getD, List.getD_eq_getElem _ _ (by rw [hlenf]; exact v.2)]
        simp [f]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [hlenf, Nat.succ_mul]; omega)]
        simp only [hlenf, show (k + 1) * I.1 + v.1 - I.1 = k * I.1 + v.1 by
          rw [Nat.succ_mul]; omega, ← List.getD_eq_getElem?_getD]
        exact ih k (by simpa using hidx)
  simpa [f] using hrow (List.finRange I.1) u.1 (by simp)

private lemma computableInPolyTime_finGraph_bits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma computableInPolyTime_finGraph_n :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  (((computableInPolyTime_length SimpleGraph.encodeFinGraph).of_eq fun I ↦
    SimpleGraph.length_encodeFinGraph I).comp computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]; exact Nat.sqrt_eq I.1

private noncomputable def verifyPartialTwoTreeLarge (I : SimpleGraph.FinGraph) (w : List Bool) :
    Bool :=
  let n := I.1
  let N := n * n
  let adj := SimpleGraph.encodeFinGraph I
  let gBit (u v : ℕ) : ℕ := nthUnaryToken w (u * n + v)
  let pVal (i : ℕ) : ℕ := nthUnaryToken w (N + i)
  let cNoLoop := (List.range n).all fun u ↦ decide (gBit u u = 0)
  let cGraph := (List.range N).all fun k ↦
    let u := k / n
    let v := k % n
    decide (gBit u v ≤ 1) && decide (gBit u v = gBit v u) &&
      (!(adj.getD (u * n + v) false) || decide (gBit u v = 1))
  let cPermBounds := (List.range n).all fun i ↦ decide (pVal i < n)
  let cPermSurj := (List.range n).all fun v ↦ (List.range n).any fun i ↦ decide (pVal i = v)
  let cPEO := (List.range n).all fun i ↦ (List.range n).all fun j ↦ (List.range n).all fun k ↦
    !(decide (i < j) && decide (i < k) && !(decide (j = k)) &&
        decide (gBit (pVal i) (pVal j) = 1) && decide (gBit (pVal i) (pVal k) = 1)) ||
      decide (gBit (pVal j) (pVal k) = 1)
  let cDeg := (List.range n).all fun i ↦
    decide (((List.range n).filter fun j ↦ decide (i < j) &&
      decide (gBit (pVal i) (pVal j) = 1)).length ≤ 2)
  cNoLoop && cGraph && cPermBounds && cPermSurj && cPEO && cDeg

private noncomputable def verifyPartialTwoTree (p : SimpleGraph.FinGraph × List Bool) : Bool :=
  decide (p.1.1 ≤ 3) || verifyPartialTwoTreeLarge p.1 p.2

private lemma computableInPolyTime_verifyPartialTwoTree :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph id) encodeBool
      verifyPartialTwoTree := by
  let enc0 := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hI0 : ComputableInPolyTime enc0 SimpleGraph.encodeFinGraph Prod.fst := pfst
  have hw0 : ComputableInPolyTime enc0 (id : List Bool → List Bool) Prod.snd := psnd
  have hn0 : ComputableInPolyTime enc0 unaryUnit (fun p ↦ p.1.1) :=
    hI0.comp computableInPolyTime_finGraph_n
  have hN0 := pmul hn0 hn0
  have hp10 : ComputableInPolyTime enc1 enc0 Prod.fst := pfst
  have hk1 : ComputableInPolyTime enc1 unaryUnit Prod.snd := psnd
  have hI1 := hp10.comp hI0
  have hw1 := hp10.comp hw0
  have hn1 := hp10.comp hn0
  have hN1 := hp10.comp hN0
  have pbit1 {u v : (SimpleGraph.FinGraph × List Bool) × ℕ → ℕ}
      (hu : ComputableInPolyTime enc1 unaryUnit u)
      (hv : ComputableInPolyTime enc1 unaryUnit v) :
      ComputableInPolyTime enc1 unaryUnit
        (fun q ↦ nthUnaryToken q.1.2 (u q * q.1.1.1 + v q)) :=
    (hw1.prodMk (padd (pmul hu hn1) hv)).comp computableInPolyTime_nthUnaryToken
  have hpval1 : ComputableInPolyTime enc1 unaryUnit
      (fun q ↦ nthUnaryToken q.1.2 (q.1.1.1 * q.1.1.1 + q.2)) :=
    (hw1.prodMk (padd hN1 hk1)).comp computableInPolyTime_nthUnaryToken
  have hu1 := (hk1.prodMk hn1).comp computableInPolyTime_div_unary
  have hv1 := (hk1.prodMk hn1).comp computableInPolyTime_mod_unary
  have hcNoLoop := hn0.forall_lt (peq (pbit1 hk1 hk1) (pconst 0))
  have hcGraph := hN0.forall_lt
    (((ple (pbit1 hu1 hv1) (pconst 1)).and (peq (pbit1 hu1 hv1) (pbit1 hv1 hu1))).and
      ((((hI1.comp computableInPolyTime_finGraph_bits).prodMk (padd (pmul hu1 hn1) hv1)).comp
        computableInPolyTime_list_getD).not.or (peq (pbit1 hu1 hv1) (pconst 1))))
  have hcPermBounds := hn0.forall_lt (plt hpval1 hn1)
  have hp21 : ComputableInPolyTime enc2 enc1 Prod.fst := pfst
  have hi2 : ComputableInPolyTime enc2 unaryUnit Prod.snd := psnd
  have hw2 := hp21.comp hw1
  have hn2 := hp21.comp hn1
  have hN2 := hp21.comp hN1
  have pval2 {idx : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ → ℕ}
      (hidx : ComputableInPolyTime enc2 unaryUnit idx) :
      ComputableInPolyTime enc2 unaryUnit
        (fun q ↦ nthUnaryToken q.1.1.2 (q.1.1.1.1 * q.1.1.1.1 + idx q)) :=
    (hw2.prodMk (padd hN2 hidx)).comp computableInPolyTime_nthUnaryToken
  have pbit2 {u v : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ → ℕ}
      (hu : ComputableInPolyTime enc2 unaryUnit u)
      (hv : ComputableInPolyTime enc2 unaryUnit v) :
      ComputableInPolyTime enc2 unaryUnit
        (fun q ↦ nthUnaryToken q.1.1.2 (u q * q.1.1.1.1 + v q)) :=
    (hw2.prodMk (padd (pmul hu hn2) hv)).comp computableInPolyTime_nthUnaryToken
  have hcPermSurj := hn0.forall_lt (hn1.exists_lt (peq (pval2 hi2) (hp21.comp hk1)))
  have hcDeg := hn0.forall_lt (ple (hn1.count_lt
    ((plt (hp21.comp hk1) hi2).and
      (peq (pbit2 (pval2 (hp21.comp hk1)) (pval2 hi2)) (pconst 1)))) (pconst 2))
  have hp32 : ComputableInPolyTime enc3 enc2 Prod.fst := pfst
  have hk3 : ComputableInPolyTime enc3 unaryUnit Prod.snd := psnd
  have hw3 := hp32.comp hw2
  have hn3 := hp32.comp hn2
  have hN3 := hp32.comp hN2
  have hi3 := hp32.comp (hp21.comp hk1)
  have hj3 := hp32.comp hi2
  have pval3 {idx : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ → ℕ}
      (hidx : ComputableInPolyTime enc3 unaryUnit idx) :
      ComputableInPolyTime enc3 unaryUnit
        (fun r ↦ nthUnaryToken r.1.1.1.2 (r.1.1.1.1.1 * r.1.1.1.1.1 + idx r)) :=
    (hw3.prodMk (padd hN3 hidx)).comp computableInPolyTime_nthUnaryToken
  have pbit3 {u v : (((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ) × ℕ → ℕ}
      (hu : ComputableInPolyTime enc3 unaryUnit u)
      (hv : ComputableInPolyTime enc3 unaryUnit v) :
      ComputableInPolyTime enc3 unaryUnit
        (fun r ↦ nthUnaryToken r.1.1.1.2 (u r * r.1.1.1.1.1 + v r)) :=
    (hw3.prodMk (padd (pmul hu hn3) hv)).comp computableInPolyTime_nthUnaryToken
  have hPrem3 := ((((plt hi3 hj3).and (plt hi3 hk3)).and (peq hj3 hk3).not).and
    (peq (pbit3 (pval3 hi3) (pval3 hj3)) (pconst 1))).and
    (peq (pbit3 (pval3 hi3) (pval3 hk3)) (pconst 1))
  have hcPEO := hn0.forall_lt (hn1.forall_lt (hn2.forall_lt
    (hPrem3.not.or (peq (pbit3 (pval3 hj3) (pval3 hk3)) (pconst 1)))))
  exact ((ple hn0 (pconst 3)).or
    ((((hcNoLoop.and hcGraph).and hcPermBounds).and hcPermSurj).and (hcPEO.and hcDeg))).of_eq
    fun _ ↦ by
      dsimp only [verifyPartialTwoTree, verifyPartialTwoTreeLarge, Function.comp_apply]
      simp only [Bool.and_assoc]

private lemma count_range_eq_card_filter (m : ℕ) (P : ℕ → Bool) :
    ((List.range m).filter P).length =
      ((Finset.univ : Finset (Fin m)).filter fun i ↦ P i.1 = true).card := by
  classical
  have hfr : ((List.finRange m).filter fun i ↦ P i.1).length =
      ((Finset.univ : Finset (Fin m)).filter fun i ↦ P i.1 = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]; congr 1; ext i; simp
  have hmap : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfr, ← hmap, List.filter_map, List.length_map]; rfl

private lemma verifyPartialTwoTreeLarge_sound {I : SimpleGraph.FinGraph} {w : List Bool}
    (hn : 4 ≤ I.1) (hV : verifyPartialTwoTreeLarge I w = true) : I.2.HasTreewidthLe 2 := by
  classical
  rcases I with ⟨n, G⟩; dsimp only at hn ⊢
  have hn_pos : 0 < n := by omega
  set N := n * n
  simp only [verifyPartialTwoTreeLarge, show n * n = N from rfl, Bool.and_eq_true,
    List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hV
  rcases hV with ⟨⟨⟨⟨⟨hcNoLoop, hcGraph⟩, hcPermBounds⟩, hcPermSurj⟩, hcPEO⟩, hcDeg⟩
  have hpair : ∀ {u v : ℕ}, u < n → v < n →
      nthUnaryToken w (u * n + v) ≤ 1 ∧
        nthUnaryToken w (u * n + v) = nthUnaryToken w (v * n + u) ∧
        ((SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (u * n + v) false = true →
          nthUnaryToken w (u * n + v) = 1) := fun {u v} hu hv ↦ by
    have hk : u * n + v < N := by
      change u * n + v < n * n
      nlinarith
    have hdiv : (u * n + v) / n = u := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt hv, Nat.zero_add]
    have hmod : (u * n + v) % n = v := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    have h := hcGraph (u * n + v) hk
    rw [hdiv, hmod] at h
    exact ⟨h.1.1, h.1.2, fun hbit ↦ h.2.resolve_left (by rw [hbit]; decide)⟩
  let G' : SimpleGraph (Fin n) :=
    { Adj := fun u v ↦ nthUnaryToken w (u.1 * n + v.1) = 1
      symm := ⟨fun u v h ↦ (hpair u.2 v.2).2.1.symm.trans h⟩
      loopless := ⟨fun u h ↦ by rw [hcNoLoop u.1 u.2] at h; cases h⟩ }
  have hle : G ≤ G' := fun u v hadj ↦ (hpair u.2 v.2).2.2
    (by rw [encodeFinGraph_getD_eq ⟨n, G⟩ u v, decide_eq_true_eq]; exact hadj)
  let σFun : Fin n → Fin n := fun i ↦ ⟨nthUnaryToken w (N + i.1), hcPermBounds i.1 i.2⟩
  have hsurj : Function.Surjective σFun := fun v ↦ by
    obtain ⟨i, hi, hiv⟩ := hcPermSurj v.1 v.2
    exact ⟨⟨i, hi⟩, Fin.ext hiv⟩
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofBijective σFun ((Fintype.bijective_iff_surjective_and_card σFun).mpr ⟨hsurj, rfl⟩)
  have hσ_val : ∀ i : Fin n, (σ i).1 = nthUnaryToken w (N + i.1) := fun _ ↦ rfl
  refine hasTreewidthLe_fin_iff_exists_perm_peo_forwardDeg_le.mpr ⟨G', σ, hle, ?_, ?_⟩
  · intro i j k hij hik hjk hadj₁ hadj₂
    change nthUnaryToken w ((σ j).1 * n + (σ k).1) = 1
    rw [hσ_val, hσ_val]
    have hpeo := hcPEO i.1 i.2 j.1 j.2 k.1 k.2
    rcases hpeo with hnot | hok
    · exfalso
      have h1 : G'.Adj (σ i) (σ j) := hadj₁
      have h2 : G'.Adj (σ i) (σ k) := hadj₂
      change nthUnaryToken w ((σ i).1 * n + (σ j).1) = 1 at h1
      change nthUnaryToken w ((σ i).1 * n + (σ k).1) = 1 at h2
      rw [hσ_val, hσ_val] at h1 h2
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
        decide_eq_false_iff_not] at hnot
      rcases hnot with (((h' | h') | h') | h') | h'
      · exact h' (Fin.lt_def.mp hij)
      · exact h' (Fin.lt_def.mp hik)
      · exact hjk (Fin.ext h')
      · exact h' h1
      · exact h' h2
    · exact hok
  · intro i
    have hcount := hcDeg i.1 i.2
    rw [count_range_eq_card_filter] at hcount
    refine le_trans (Finset.card_le_card fun j hj ↦ ?_) hcount
    rw [mem_forwardNbrFinset_iff] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Fin.lt_def.mpr hj.1, by simpa [G', hσ_val] using hj.2⟩

private lemma exists_partialTwoTreeCert {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n))
    (htw : G.HasTreewidthLe 2) :
    ∃ w : List Bool, w.length ≤ 2 * (n * n) * (n * n) ∧
      verifyPartialTwoTreeLarge ⟨n, G⟩ w = true := by
  classical
  have hn_pos : 0 < n := by omega
  obtain ⟨G', σ, hle, hpeo, hdeg⟩ := hasTreewidthLe_fin_iff_exists_perm_peo_forwardDeg_le.mp htw
  set N := n * n
  let ts : List ℕ := (List.finRange (N + n)).map fun r ↦
    if hr : r.1 < N then
      (if G'.Adj ⟨r.1 / n, Nat.div_lt_of_lt_mul hr⟩ ⟨r.1 % n, Nat.mod_lt r.1 hn_pos⟩
        then 1 else 0)
    else (σ ⟨r.1 - N, by have := r.2; omega⟩).1
  have hts_len : ts.length = N + n := by simp [ts]
  have hts_bound : ∀ x ∈ ts, x ≤ n := fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    by_cases hrN : r.1 < N
    · simp only [hrN, ↓reduceDIte]; split_ifs <;> omega
    · simp only [hrN, ↓reduceDIte]; exact le_of_lt (σ _).2
  have hlen_le : ∀ L : List ℕ, (∀ x ∈ L, x ≤ n) →
      (L.flatMap encodeUnaryNat).length ≤ L.length * (n + 1) := by
    intro L; induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hx
      rw [List.flatMap_cons, List.length_append, length_encodeUnaryNat, List.length_cons,
        Nat.add_one_mul]
      have h1 := hx x List.mem_cons_self
      have h2 := ih fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
      omega
  let w : List Bool := ts.flatMap encodeUnaryNat
  have hw_len : w.length ≤ 2 * N * N := by
    calc w.length
      _ ≤ ts.length * (n + 1) := hlen_le ts hts_bound
      _ = (N + n) * (n + 1) := by rw [hts_len]
      _ ≤ (N + N) * N := by
        have h1 : n ≤ N := Nat.le_mul_self n
        have h2 : n + 1 ≤ N := by change n + 1 ≤ n * n; nlinarith
        exact Nat.mul_le_mul (Nat.add_le_add_left h1 N) h2
      _ = 2 * N * N := by ring
  have hgBit : ∀ {u v : Fin n}, nthUnaryToken w (u.1 * n + v.1) = if G'.Adj u v then 1 else 0 := by
    intro u v
    have hk : u.1 * n + v.1 < N := by change u.1 * n + v.1 < n * n; nlinarith [u.2, v.2]
    have hdiv : (u.1 * n + v.1) / n = u.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn_pos, Nat.div_eq_of_lt v.2, Nat.zero_add]
    have hmod : (u.1 * n + v.1) % n = v.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2]
    rw [nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem _ _ (by simp [ts]; omega)]
    simp [ts, hk, hdiv, hmod]
  have hpVal : ∀ i : Fin n, nthUnaryToken w (N + i.1) = (σ i).1 := fun i ↦ by
    rw [nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem _ _ (by simp [ts])]
    simp [ts]
  refine ⟨w, hw_len, ?_⟩
  simp only [verifyPartialTwoTreeLarge, show n * n = N from rfl, Bool.and_eq_true,
    List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro u hu; rw [hgBit (u := ⟨u, hu⟩) (v := ⟨u, hu⟩)]; simp
  · intro k hk
    let u : Fin n := ⟨k / n, Nat.div_lt_of_lt_mul hk⟩
    let v : Fin n := ⟨k % n, Nat.mod_lt k hn_pos⟩
    rw [hgBit (u := u) (v := v), hgBit (u := v) (v := u)]
    refine ⟨⟨by split_ifs <;> omega, by
      by_cases h : G'.Adj u v
      · simp [h, h.symm]
      · have h' : ¬ G'.Adj v u := fun hvu ↦ h hvu.symm
        simp [h, h']⟩, ?_⟩
    by_cases hbit : (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (u.1 * n + v.1) false = true
    · right
      rw [encodeFinGraph_getD_eq ⟨n, G⟩ u v, decide_eq_true_eq] at hbit
      simp [hle hbit]
    · exact Or.inl (Bool.eq_false_iff.mpr hbit)
  · intro i hi; rw [hpVal ⟨i, hi⟩]; exact (σ ⟨i, hi⟩).2
  · intro v hv; refine ⟨(σ.symm ⟨v, hv⟩).1, (σ.symm ⟨v, hv⟩).2, ?_⟩
    rw [hpVal]; simp
  · intro i hi j hj k hk
    have hpi : nthUnaryToken w (N + i) = (σ ⟨i, hi⟩).1 := hpVal ⟨i, hi⟩
    have hpj : nthUnaryToken w (N + j) = (σ ⟨j, hj⟩).1 := hpVal ⟨j, hj⟩
    have hpk : nthUnaryToken w (N + k) = (σ ⟨k, hk⟩).1 := hpVal ⟨k, hk⟩
    by_cases hcond : i < j ∧ i < k ∧ j ≠ k ∧
        G'.Adj (σ ⟨i, hi⟩) (σ ⟨j, hj⟩) ∧ G'.Adj (σ ⟨i, hi⟩) (σ ⟨k, hk⟩)
    · right
      rw [hpj, hpk, hgBit (u := σ ⟨j, hj⟩) (v := σ ⟨k, hk⟩)]
      have hadj_jk := hpeo (Fin.lt_def.mpr hcond.1) (Fin.lt_def.mpr hcond.2.1)
        (fun h ↦ hcond.2.2.1 (congrArg Fin.val h)) hcond.2.2.2.1 hcond.2.2.2.2
      simp [hadj_jk]
    · left
      have hb1 : nthUnaryToken w (nthUnaryToken w (N + i) * n + nthUnaryToken w (N + j)) =
          if G'.Adj (σ ⟨i, hi⟩) (σ ⟨j, hj⟩) then 1 else 0 := by
        rw [hpi, hpj]; exact hgBit
      have hb2 : nthUnaryToken w (nthUnaryToken w (N + i) * n + nthUnaryToken w (N + k)) =
          if G'.Adj (σ ⟨i, hi⟩) (σ ⟨k, hk⟩) then 1 else 0 := by
        rw [hpi, hpk]; exact hgBit
      simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq,
        decide_eq_false_iff_not, hb1, hb2]
      by_cases h1 : i < j
      · by_cases h2 : i < k
        · by_cases h3 : j ≠ k
          · by_cases h4 : G'.Adj (σ ⟨i, hi⟩) (σ ⟨j, hj⟩)
            · right; have h5 : ¬ G'.Adj (σ ⟨i, hi⟩) (σ ⟨k, hk⟩) := fun h ↦ hcond ⟨h1, h2, h3, h4, h⟩
              simp [h5]
            · left; right; simp [h4]
          · left; left; right; exact Classical.not_not.mp h3
        · left; left; left; right; exact h2
      · left; left; left; left; exact h1
  · intro i hi
    rw [count_range_eq_card_filter]
    have hpi : nthUnaryToken w (N + i) = (σ ⟨i, hi⟩).1 := hpVal ⟨i, hi⟩
    have hsub : (Finset.univ.filter fun j : Fin n ↦
        (decide (i < j.1) && decide (nthUnaryToken w (nthUnaryToken w (N + i) * n +
          nthUnaryToken w (N + j.1)) = 1)) = true) ⊆
        forwardNbrFinset G' σ ⟨i, hi⟩ := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hj
      have hpj : nthUnaryToken w (N + j.1) = (σ j).1 := hpVal j
      rw [hpi, hpj, hgBit (u := σ ⟨i, hi⟩) (v := σ j)] at hj
      rw [mem_forwardNbrFinset_iff]
      refine ⟨Fin.lt_def.mpr hj.1, ?_⟩
      by_contra h; simp [h] at hj
    exact (Finset.card_le_card hsub).trans (hdeg ⟨i, hi⟩)

/-- Recognizing whether a finite simple graph is a partial $2$-tree (`HasTreewidthLe 2`) belongs to
`Computability.InNP SimpleGraph.encodeFinGraph`. -/
theorem partialTwoTreeFinGraphLanguage_inNP :
    InNP SimpleGraph.encodeFinGraph partialTwoTreeFinGraphLanguage := by
  rw [inNP_iff]
  refine ⟨Polynomial.C 2 * Polynomial.X * Polynomial.X, verifyPartialTwoTree,
    computableInPolyTime_verifyPartialTwoTree, fun I ↦ ?_⟩
  rw [mem_partialTwoTreeFinGraphLanguage_iff, SimpleGraph.length_encodeFinGraph]
  constructor
  · intro htw
    by_cases hn3 : I.1 ≤ 3
    · exact ⟨[], by simp, by simp [verifyPartialTwoTree, hn3]⟩
    · obtain ⟨w, hw_len, hw_ok⟩ := exists_partialTwoTreeCert (by omega) I.2 htw
      refine ⟨w, ?_, by simp [verifyPartialTwoTree, hw_ok]⟩
      simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_assoc] using hw_len
  · rintro ⟨w, _, hV⟩
    simp only [verifyPartialTwoTree, Bool.or_eq_true, decide_eq_true_eq] at hV
    rcases hV with hn3 | hLarge
    · exact (I.2.hasTreewidthLe_natCard_sub_one).mono (by rw [Nat.card_fin]; omega)
    · by_cases hn3 : I.1 ≤ 3
      · exact (I.2.hasTreewidthLe_natCard_sub_one).mono (by rw [Nat.card_fin]; omega)
      · exact verifyPartialTwoTreeLarge_sound (by omega) hLarge

end Papers.arxiv_2608_26593
