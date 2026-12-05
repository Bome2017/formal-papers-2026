module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mauro Lucci, Graciela Nasini, Paola Tolomei,
and Luis Miguel Torres, "Double-Partition Coloring problem: a unified approach for conflict-free
coloring of hypergraphs and other coloring problems in graphs", arXiv:2610.09154 (v1),
https://arxiv.org/abs/2610.09154. Original paper copyright (c) 2026 Mauro Lucci, Graciela Nasini,
Paola Tolomei, Luis Miguel Torres, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_09154.Pricing
import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of the DPCP Branch-and-Price Pricing Problem

This module formalizes the polynomial-time computational complexity of the DPCP column-generation
pricing decision problem from `arXiv:2610.09154v1` under standard Lean axioms.

## Main declarations

- `finsetBitmask`, `testBit_finsetBitmask`, `finsetBitmask_injective`, `DPCPPricingInstance`,
  `DPCPPricingInstance.ext`, `encodeDPCPPricing`, `encodeDPCPPricing_injective`,
  `dpcpPricingLanguage`, `mem_dpcpPricingLanguage_iff_reducedCost`,
  `mem_dpcpPricingLanguage_iff_hasImprovingColumn`, `yesWitnessDPCPPricing`,
  `noWitnessDPCPPricing`, `nontrivialWitnessDPCPPricing`, `nontrivialWitnessDPCPPricing_mem`,
  `nontrivialWitnessDPCPPricing_nondegenerate`, `exists_mem_and_not_mem_dpcpPricingLanguage`.
- `dpcpPricingLanguage_inNP`, `wisToDPCPPricing`, `wisToDPCPPricing_mem_iff`,
  `computableInPolyTime_wisToDPCPPricing`, `polyTimeManyOneReducible_wis_dpcpPricing`,
  `polyTimeManyOneReducible_threeSAT_dpcpPricing`, `dpcpPricingLanguage_isNPHard`,
  `dpcpPricingLanguage_isNPComplete`, `inP_dpcpPricingLanguage_iff_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.09154v1`):
- `\label{sec:branch-and-price-algo-pricing}` (lines 1189–1200): restricted pricing decision
  problem (`DPCPPricingInstance`, `dpcpPricingLanguage`, `mem_dpcpPricingLanguage_iff_reducedCost`,
  `mem_dpcpPricingLanguage_iff_hasImprovingColumn`).
- `\label{sec:branch-and-price-algo-pricing}` Proposition (lines 1223–1236): NP-membership
  (`dpcpPricingLanguage_inNP`), polynomial-time reduction from WSSP (`wisToDPCPPricing`,
  `polyTimeManyOneReducible_wis_dpcpPricing`), and NP-completeness (`dpcpPricingLanguage_isNPHard`,
  `dpcpPricingLanguage_isNPComplete`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09154

open SimpleGraph Computability

/-! ### 1. Finite Pricing Carrier, Binary Encoding, and `reducedCost` Bridge -/

private def evalBits : List Bool → ℕ
  | [] => 0 | b :: bs => (if b then 1 else 0) + 2 * evalBits bs

private lemma encodeBinaryNat_eq_cons_of_ne_zero (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]; rfl

private lemma evalBits_encodeBinaryNat (n : ℕ) : evalBits (encodeBinaryNat n) = n := by
  induction n using Nat.strong_induction_on with | ind n ih =>
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [evalBits]
  · rw [encodeBinaryNat_eq_cons_of_ne_zero n hn0, evalBits,
      ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
    by_cases h : n % 2 = 1 <;> simp [h] <;> omega

private lemma evalBits_eq_sum_range : ∀ (bs : List Bool) (m : ℕ), bs.length ≤ m →
    evalBits bs = ∑ j ∈ Finset.range m, (if bs.getD j false then 1 else 0) * 2 ^ j
  | [], _, _ => by simp [evalBits]
  | _ :: _, 0, hm => by simp at hm
  | _ :: bs, m + 1, hm => by
    rw [Finset.sum_range_succ', evalBits, evalBits_eq_sum_range bs m (by simpa using hm), add_comm]
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ',
      Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma testBit_evalBits :
    ∀ (xs : List Bool) (j : ℕ), (evalBits xs).testBit j = xs.getD j false
  | [], _ => by simp [evalBits]
  | b :: _, 0 => by cases b <;> simp [evalBits, Nat.testBit_zero, Nat.add_mul_mod_self_left]
  | b :: xs, j + 1 => by
    rw [evalBits, Nat.testBit_succ, List.getD_cons_succ, ← testBit_evalBits xs j]
    congr 1; cases b <;> simp [Nat.add_div]

/-- Dyadic bitmask `∑_{v ∈ S} 2^v.1` encoding a finite subset `S : Finset (Fin n)`. -/
def finsetBitmask {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ v ∈ S, 2 ^ v.1

/-- Bit `v.1` of `finsetBitmask S` equals `decide (v ∈ S)`. -/
theorem testBit_finsetBitmask {n : ℕ} (S : Finset (Fin n)) (v : Fin n) :
    (finsetBitmask S).testBit v.1 = decide (v ∈ S) := by
  let bs : List Bool := (List.finRange n).map fun u ↦ decide (u ∈ S)
  have he : evalBits bs = finsetBitmask S := by
    rw [evalBits_eq_sum_range bs n (by simp [bs]), ← Fin.sum_univ_eq_sum_range, finsetBitmask,
      ← show (Finset.univ : Finset (Fin n)).filter (fun u ↦ bs.getD u.1 false = true) = S by
        ext u; simp [bs, List.getD_eq_getElem?_getD], Finset.sum_filter]
    exact Finset.sum_congr rfl fun u _ ↦ by cases bs.getD u.1 false <;> simp
  rw [← he, testBit_evalBits]; simp [bs, List.getD_eq_getElem?_getD]

/-- `finsetBitmask` is injective on `Finset (Fin n)`. -/
theorem finsetBitmask_injective {n : ℕ} : Function.Injective (finsetBitmask (n := n)) :=
  fun _ _ h ↦ Finset.ext fun v ↦ by
    simpa [testBit_finsetBitmask] using congrArg (fun m ↦ m.testBit v.1) h

/-- Canonical finite instance for the DPCP column-generation pricing decision problem. -/
structure DPCPPricingInstance where
  /-- Number of vertices in the underlying graph. -/ numVertices : ℕ
  /-- Underlying simple graph on `Fin numVertices`. -/ graph : SimpleGraph (Fin numVertices)
  /-- Number of index labels for the first partition family. -/ numP : ℕ
  /-- Number of index labels for the second partition family. -/ numQ : ℕ
  /-- Vertex-to-`P`-index assignment `v ↦ i(v)`. -/ pIdx : Fin numVertices → Fin numP
  /-- Vertex-to-`Q`-index assignment `v ↦ j(v)`. -/ qIdx : Fin numVertices → Fin numQ
  /-- Predecessor `D - 1` of the common positive denominator `D = denomPred + 1`. -/ denomPred : ℕ
  /-- Numerators of nonnegative dual `P`-weights `γ_i = gammaNum i / (denomPred + 1)`. -/
  gammaNum : Fin numP → ℕ
  /-- Numerators of nonnegative dual `Q`-weights `μ_j = muNum j / (denomPred + 1)`. -/
  muNum : Fin numQ → ℕ
  /-- Already-generated stable-set pool. -/ pool : List (Finset (Fin numVertices))

/-- Extensionality for `DPCPPricingInstance`. -/
@[ext]
theorem DPCPPricingInstance.ext {I₁ I₂ : DPCPPricingInstance}
    (hn : I₁.numVertices = I₂.numVertices) (hg : HEq I₁.graph I₂.graph)
    (hp : I₁.numP = I₂.numP) (hq : I₁.numQ = I₂.numQ)
    (hpIdx : HEq I₁.pIdx I₂.pIdx) (hqIdx : HEq I₁.qIdx I₂.qIdx)
    (hd : I₁.denomPred = I₂.denomPred)
    (hgamma : HEq I₁.gammaNum I₂.gammaNum) (hmu : HEq I₁.muNum I₂.muNum)
    (hpool : HEq I₁.pool I₂.pool) : I₁ = I₂ := by
  cases I₁; cases I₂
  simp only at hn hg hp hq hpIdx hqIdx hd hgamma hmu hpool
  subst hn hp hq hd; cases hg; cases hpIdx; cases hqIdx; cases hgamma; cases hmu; cases hpool; rfl

namespace DPCPPricingInstance

/-- Underlying `SimpleGraph.FinGraph` of `I`. -/
def toFinGraph (I : DPCPPricingInstance) : SimpleGraph.FinGraph := ⟨I.numVertices, I.graph⟩
@[simp] theorem toFinGraph_fst (I : DPCPPricingInstance) : I.toFinGraph.1 = I.numVertices := rfl
@[simp] theorem toFinGraph_snd (I : DPCPPricingInstance) : I.toFinGraph.2 = I.graph := rfl

/-- Common positive integer denominator `D = I.denomPred + 1` of the rational dual variables. -/
def denom (I : DPCPPricingInstance) : ℕ := I.denomPred + 1

/-- Flat natural-number payload serialized alongside `I.toFinGraph` in `encodeDPCPPricing`. -/
def natList (I : DPCPPricingInstance) : List ℕ :=
  [I.numP, I.numQ, I.denomPred, I.pool.length] ++
    List.ofFn (fun v : Fin I.numVertices ↦ (I.pIdx v).1) ++
    List.ofFn (fun v : Fin I.numVertices ↦ (I.qIdx v).1) ++
    List.ofFn I.gammaNum ++ List.ofFn I.muNum ++ I.pool.map finsetBitmask

/-- Partition `P` of `Fin I.numVertices` formed by the nonempty fibers of `I.pIdx`. -/
def partitionP (I : DPCPPricingInstance) : Set (Set (Fin I.numVertices)) :=
  {p | p.Nonempty ∧ ∃ i : Fin I.numP, p = {v | I.pIdx v = i}}

/-- Partition `Q` of `Fin I.numVertices` formed by the nonempty fibers of `I.qIdx`. -/
def partitionQ (I : DPCPPricingInstance) : Set (Set (Fin I.numVertices)) :=
  {q | q.Nonempty ∧ ∃ j : Fin I.numQ, q = {v | I.qIdx v = j}}

/-- `I.partitionP` is a partition of `Fin I.numVertices`. -/
theorem isPartition_partitionP (I : DPCPPricingInstance) : Setoid.IsPartition I.partitionP :=
  ⟨fun h ↦ h.1.ne_empty rfl, fun v ↦ ⟨{u | I.pIdx u = I.pIdx v},
    ⟨⟨⟨v, rfl⟩, ⟨I.pIdx v, rfl⟩⟩, rfl⟩, fun p ⟨⟨_, i, hp⟩, hv⟩ ↦ by
      rw [hp] at hv ⊢; have hi : I.pIdx v = i := hv; simp [hi]⟩⟩

/-- `I.partitionQ` is a partition of `Fin I.numVertices`. -/
theorem isPartition_partitionQ (I : DPCPPricingInstance) : Setoid.IsPartition I.partitionQ :=
  ⟨fun h ↦ h.1.ne_empty rfl, fun v ↦ ⟨{u | I.qIdx u = I.qIdx v},
    ⟨⟨⟨v, rfl⟩, ⟨I.qIdx v, rfl⟩⟩, rfl⟩, fun q ⟨⟨_, j, hq⟩, hv⟩ ↦ by
      rw [hq] at hv ⊢; have hj : I.qIdx v = j := hv; simp [hj]⟩⟩

/-- Rational dual `P`-weight function `γ : Set (Fin I.numVertices) → ℝ`. -/
noncomputable def dualGamma (I : DPCPPricingInstance) (p : Set (Fin I.numVertices)) : ℝ := by
  classical
  exact if h : p.Nonempty ∧ ∃ i : Fin I.numP, p = {v | I.pIdx v = i} then
    (I.gammaNum h.2.choose : ℝ) / (I.denom : ℝ) else 0

/-- Rational dual `Q`-weight function `μ : Set (Fin I.numVertices) → ℝ`. -/
noncomputable def dualMu (I : DPCPPricingInstance) (q : Set (Fin I.numVertices)) : ℝ := by
  classical
  exact if h : q.Nonempty ∧ ∃ j : Fin I.numQ, q = {v | I.qIdx v = j} then
    (I.muNum h.2.choose : ℝ) / (I.denom : ℝ) else 0

/-- Set of vertex finsets belonging to `I.pool`. -/
def poolSet (I : DPCPPricingInstance) : Set (Finset (Fin I.numVertices)) := {S | S ∈ I.pool}

theorem dualGamma_fiber (I : DPCPPricingInstance) {i : Fin I.numP}
    (hne : ({v : Fin I.numVertices | I.pIdx v = i}).Nonempty) :
    I.dualGamma {v | I.pIdx v = i} = (I.gammaNum i : ℝ) / (I.denom : ℝ) := by
  classical
  dsimp only [dualGamma]; split_ifs with hex
  · obtain ⟨v₀, hv₀⟩ := hne
    have hv₀' : v₀ ∈ {v : Fin I.numVertices | I.pIdx v = hex.2.choose} := hex.2.choose_spec ▸ hv₀
    rw [hv₀'.symm.trans hv₀]
  · exact False.elim (hex ⟨hne, i, rfl⟩)

theorem dualMu_fiber (I : DPCPPricingInstance) {j : Fin I.numQ}
    (hne : ({v : Fin I.numVertices | I.qIdx v = j}).Nonempty) :
    I.dualMu {v | I.qIdx v = j} = (I.muNum j : ℝ) / (I.denom : ℝ) := by
  classical
  dsimp only [dualMu]; split_ifs with hex
  · obtain ⟨v₀, hv₀⟩ := hne
    have hv₀' : v₀ ∈ {v : Fin I.numVertices | I.qIdx v = hex.2.choose} := hex.2.choose_spec ▸ hv₀
    rw [hv₀'.symm.trans hv₀]
  · exact False.elim (hex ⟨hne, j, rfl⟩)

end DPCPPricingInstance

/-- Canonical binary encoding of `I : DPCPPricingInstance` over `Bool ⊕ Bool`. -/
noncomputable def encodeDPCPPricing (I : DPCPPricingInstance) : List (Bool ⊕ Bool) :=
  encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNatList (I.toFinGraph, I.natList)

theorem encodeDPCPPricing_def (I : DPCPPricingInstance) :
    encodeDPCPPricing I =
      encodeProdList SimpleGraph.encodeFinGraph encodeBinaryNatList (I.toFinGraph, I.natList) := rfl

@[simp]
theorem encodeDPCPPricing_apply (I : DPCPPricingInstance) :
    encodeDPCPPricing I =
      (SimpleGraph.encodeFinGraph I.toFinGraph).map Sum.inl ++
        (encodeBinaryNatList I.natList).map Sum.inr :=
  encodeProdList_apply SimpleGraph.encodeFinGraph encodeBinaryNatList I.toFinGraph I.natList

theorem length_encodeDPCPPricing (I : DPCPPricingInstance) :
    (encodeDPCPPricing I).length =
      I.numVertices * I.numVertices + (encodeBinaryNatList I.natList).length := by simp

private lemma encodeProdList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
  Prod.ext
    (ha (by simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getLeft?) h))
    (hb (by simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using congrArg (List.filterMap Sum.getRight?) h))

/-- `encodeDPCPPricing` is injective on `DPCPPricingInstance`. -/
theorem encodeDPCPPricing_injective : Function.Injective encodeDPCPPricing := by
  rintro ⟨n₁, G₁, p₁, q₁, pIdx₁, qIdx₁, d₁, g₁, m₁, pool₁⟩
    ⟨n₂, G₂, p₂, q₂, pIdx₂, qIdx₂, d₂, g₂, m₂, pool₂⟩ h
  have hfg := Prod.mk.inj (encodeProdList_injective SimpleGraph.encodeFinGraph_injective
    encodeBinaryNatList_injective h)
  obtain ⟨rfl, hG⟩ := Sigma.mk.inj hfg.1; subst hG
  dsimp only [DPCPPricingInstance.natList] at hfg
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq] at hfg
  rcases hfg.2 with ⟨rfl, rfl, rfl, _, hr1⟩
  obtain ⟨hpIdx, hr2⟩ := List.append_inj hr1 (by simp)
  obtain ⟨hqIdx, hr3⟩ := List.append_inj hr2 (by simp)
  obtain ⟨hg, hr4⟩ := List.append_inj hr3 (by simp)
  obtain ⟨hm, hpool⟩ := List.append_inj hr4 (by simp)
  have hfin {m} {f₁ f₂ : Fin n₁ → Fin m}
      (hf : List.ofFn (fun v ↦ (f₁ v).1) = List.ofFn (fun v ↦ (f₂ v).1)) : f₁ = f₂ :=
    funext fun v ↦ Fin.ext <| by
      simpa [List.getD_eq_getElem?_getD] using congrArg (fun l ↦ l.getD v.1 0) hf
  rw [hfin hpIdx, hfin hqIdx, List.ofFn_injective hg, List.ofFn_injective hm,
    (List.map_injective_iff.mpr finsetBitmask_injective) hpool]

private lemma sum_activeParts_fiber {V ι : Type*} [Finite V] [DecidableEq ι]
    (idx : V → ι) (num : ι → ℕ) (denom : ℕ) (γ : Set V → ℝ)
    (hγ : ∀ i : ι, ({v : V | idx v = i}).Nonempty → γ {v | idx v = i} = (num i : ℝ) / (denom : ℝ))
    (S : Finset V) :
    ∑ p ∈ (Set.toFinite (activeParts {p | p.Nonempty ∧ ∃ i : ι, p = {v | idx v = i}}
      (S : Set V))).toFinset, γ p = (∑ i ∈ S.image idx, (num i : ℝ)) / (denom : ℝ) := by
  classical
  have heq : (Set.toFinite (activeParts {p | p.Nonempty ∧ ∃ i : ι, p = {v | idx v = i}}
      (S : Set V))).toFinset = (S.image idx).image (fun i : ι ↦ {v : V | idx v = i}) := by
    ext p; simp only [Set.Finite.mem_toFinset, mem_activeParts_iff, Set.mem_ofPred_eq,
      Finset.mem_image]
    exact ⟨fun ⟨⟨_, i, hp⟩, v, hvS, hvi⟩ ↦ ⟨i, ⟨v, hvS, (Set.ext_iff.mp hp v).mp hvi⟩, hp.symm⟩,
      fun ⟨i, ⟨v, hvS, hvi⟩, hp⟩ ↦
        ⟨⟨⟨v, (Set.ext_iff.mp hp v).mp hvi⟩, i, hp.symm⟩, v, hvS, (Set.ext_iff.mp hp v).mp hvi⟩⟩
  have hinj : Set.InjOn (fun i : ι ↦ ({v : V | idx v = i})) (S.image idx : Set ι) :=
    fun i₁ hi₁ _ _ h ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi₁; exact (Set.ext_iff.mp h v).mp rfl
  rw [heq, Finset.sum_image hinj, Finset.sum_div]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi; exact hγ (idx v) ⟨v, rfl⟩

/-- Decision language of `DPCPPricingInstance`s admitting an independent set outside `I.pool` with
strictly negative reduced cost. -/
def dpcpPricingLanguage : Set DPCPPricingInstance :=
  {I : DPCPPricingInstance |
    ∃ S : Finset (Fin I.numVertices),
      I.graph.IsIndepSet (S : Set (Fin I.numVertices)) ∧ S ∉ I.pool ∧
        (I.denomPred + 1) + ∑ j ∈ S.image I.qIdx, I.muNum j < ∑ i ∈ S.image I.pIdx, I.gammaNum i}

theorem dpcpPricingLanguage_def :
    dpcpPricingLanguage =
      {I : DPCPPricingInstance |
        ∃ S : Finset (Fin I.numVertices),
          I.graph.IsIndepSet (S : Set (Fin I.numVertices)) ∧ S ∉ I.pool ∧
            (I.denomPred + 1) + ∑ j ∈ S.image I.qIdx, I.muNum j <
              ∑ i ∈ S.image I.pIdx, I.gammaNum i} := rfl

/-- Exact bridge between `dpcpPricingLanguage` and `reducedCost` from `Pricing.lean`. -/
theorem mem_dpcpPricingLanguage_iff_reducedCost {I : DPCPPricingInstance} :
    I ∈ dpcpPricingLanguage ↔
      ∃ S : Finset (Fin I.numVertices),
        I.graph.IsIndepSet (S : Set (Fin I.numVertices)) ∧ S ∉ I.poolSet ∧
          reducedCost I.partitionP I.partitionQ I.dualGamma I.dualMu S < 0 := by
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hd : (0 : ℝ) < I.denom := by
    dsimp only [DPCPPricingInstance.denom]; exact_mod_cast Nat.succ_pos I.denomPred
  rw [reducedCost_lt_zero_iff, pricingWeight_def, DPCPPricingInstance.partitionP,
    DPCPPricingInstance.partitionQ,
    sum_activeParts_fiber I.pIdx I.gammaNum I.denom I.dualGamma (fun _ ↦ I.dualGamma_fiber) S,
    sum_activeParts_fiber I.qIdx I.muNum I.denom I.dualMu (fun _ ↦ I.dualMu_fiber) S,
    ← sub_div, lt_div_iff₀ hd, one_mul]
  dsimp only [DPCPPricingInstance.denom]
  have hcast : ((I.denomPred + 1 : ℕ) : ℝ) + ∑ j ∈ S.image I.qIdx, (I.muNum j : ℝ) <
      ∑ i ∈ S.image I.pIdx, (I.gammaNum i : ℝ) ↔
      (I.denomPred + 1) + ∑ j ∈ S.image I.qIdx, I.muNum j < ∑ i ∈ S.image I.pIdx, I.gammaNum i :=
    by exact_mod_cast Iff.rfl
  rw [← hcast]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Membership in `dpcpPricingLanguage` holds if and only if `HasImprovingColumn` holds for `I`. -/
theorem mem_dpcpPricingLanguage_iff_hasImprovingColumn {I : DPCPPricingInstance} :
    I ∈ dpcpPricingLanguage ↔
      HasImprovingColumn I.graph I.partitionP I.partitionQ I.dualGamma I.dualMu I.poolSet :=
  mem_dpcpPricingLanguage_iff_reducedCost

/-- Concrete yes-instance of `dpcpPricingLanguage` on 1 vertex with empty column pool. -/
def yesWitnessDPCPPricing : DPCPPricingInstance :=
  ⟨1, ⊥, 1, 1, fun _ ↦ ⟨0, Nat.zero_lt_one⟩, fun _ ↦ ⟨0, Nat.zero_lt_one⟩, 0, fun _ ↦ 2,
    fun _ ↦ 0, []⟩

/-- Concrete no-instance of `dpcpPricingLanguage` with `{0}` already in `pool`. -/
def noWitnessDPCPPricing : DPCPPricingInstance :=
  ⟨1, ⊥, 1, 1, fun _ ↦ ⟨0, Nat.zero_lt_one⟩, fun _ ↦ ⟨0, Nat.zero_lt_one⟩, 0, fun _ ↦ 2,
    fun _ ↦ 0, [{(0 : Fin 1)}]⟩

theorem yesWitnessDPCPPricing_mem : yesWitnessDPCPPricing ∈ dpcpPricingLanguage := by
  rw [dpcpPricingLanguage_def, Set.mem_ofPred_eq]
  refine ⟨{⟨0, Nat.zero_lt_one⟩},
    fun u _ w _ hne ↦ absurd (Subsingleton.elim (α := Fin 1) u w) hne, List.not_mem_nil, ?_⟩
  rw [Finset.image_singleton, Finset.image_singleton]; simp only [Finset.sum_singleton]; decide

theorem noWitnessDPCPPricing_not_mem : noWitnessDPCPPricing ∉ dpcpPricingLanguage := by
  rw [dpcpPricingLanguage_def, Set.mem_ofPred_eq]; rintro ⟨S, _, hpool, hlt⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · rw [Finset.image_empty, Finset.image_empty] at hlt
    simp only [Finset.sum_empty, add_zero, Nat.not_lt_zero] at hlt
  · have hS : S = {⟨0, Nat.zero_lt_one⟩} := Finset.ext fun u ↦ by
      have hu : u = v := Subsingleton.elim (α := Fin 1) u v
      have hv0 : v = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) v _
      rw [hu, Finset.mem_singleton, ← hv0]
      exact ⟨fun _ ↦ rfl, fun _ ↦ hv⟩
    exact hpool (hS ▸ List.Mem.head [])

/-- Non-vacuity: `dpcpPricingLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_dpcpPricingLanguage :
    ∃ I₁ I₂ : DPCPPricingInstance, I₁ ∈ dpcpPricingLanguage ∧ I₂ ∉ dpcpPricingLanguage :=
  ⟨yesWitnessDPCPPricing, noWitnessDPCPPricing,
    yesWitnessDPCPPricing_mem, noWitnessDPCPPricing_not_mem⟩

/-- Concrete non-degenerate 4-vertex pricing witness with edges `{0, 1}` and `{2, 3}`, 2-element
partition fibers (`![0, 0, 1, 1]`, `![0, 1, 0, 1]`), denominator `2`, positive dual numerators
`![3, 3]` and `![1, 1]`, and non-empty stable-set pool `[{0, 2}]`. -/
def nontrivialWitnessDPCPPricing : DPCPPricingInstance :=
  ⟨4, { Adj := fun u v ↦ u ≠ v ∧ u.1 / 2 = v.1 / 2
        symm := ⟨fun _ _ ⟨hne, hdiv⟩ ↦ ⟨hne.symm, hdiv.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ },
    2, 2, ![0, 0, 1, 1], ![0, 1, 0, 1], 1, ![3, 3], ![1, 1], [{0, 2}]⟩

/-- `nontrivialWitnessDPCPPricing` belongs to `dpcpPricingLanguage`, witnessed by `{0, 3}`. -/
theorem nontrivialWitnessDPCPPricing_mem : nontrivialWitnessDPCPPricing ∈ dpcpPricingLanguage := by
  rw [dpcpPricingLanguage_def, Set.mem_ofPred_eq]; dsimp only [nontrivialWitnessDPCPPricing]
  refine ⟨{0, 3}, fun u hu v hv hne ⟨_, hdiv⟩ ↦ ?_, fun h ↦ absurd
    (List.mem_singleton.mp h ▸ (by decide : (3 : Fin 4) ∈ ({0, 3} : Finset (Fin 4)))) (by decide),
    by decide⟩
  rcases Finset.mem_insert.mp (Finset.mem_coe.mp hu) with rfl | hu3 <;>
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hv3
  · exact hne rfl
  · obtain rfl := Finset.mem_singleton.mp hv3; exact absurd hdiv (by decide)
  · obtain rfl := Finset.mem_singleton.mp hu3; exact absurd hdiv (by decide)
  · exact hne ((Finset.mem_singleton.mp hu3).trans (Finset.mem_singleton.mp hv3).symm)

/-- Non-degeneracy of `nontrivialWitnessDPCPPricing`: its graph is neither empty (`⊥`) nor
complete (`⊤`), and it belongs to `dpcpPricingLanguage`. -/
theorem nontrivialWitnessDPCPPricing_nondegenerate :
    nontrivialWitnessDPCPPricing.graph ≠ ⊥ ∧
      nontrivialWitnessDPCPPricing.graph ≠ ⊤ ∧
      nontrivialWitnessDPCPPricing ∈ dpcpPricingLanguage := by
  refine ⟨?_, ?_, nontrivialWitnessDPCPPricing_mem⟩
  · dsimp only [nontrivialWitnessDPCPPricing]; intro hbot
    exact (congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 0 1) hbot).mp ⟨by decide, by decide⟩
  · dsimp only [nontrivialWitnessDPCPPricing]; intro htop
    exact absurd ((congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 0 2) htop).mpr
      ((SimpleGraph.top_adj 0 2).mpr (by decide))).2 (by decide)

/-! ### 2. Polynomial-Time Extractors, Binary Arithmetic, and `InNP` -/

section PolyTimeHelpers
variable {α β γ δ αΓ βΓ γΓ δΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
  {ec : γ → List γΓ} {ed : δ → List δΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pfst2 [Finite αΓ] [Finite βΓ] [Finite γΓ] :
    ComputableInPolyTime (encodeProdList (encodeProdList ea eb) ec) ea (fun q ↦ q.1.1) :=
  pfst.comp pfst
private lemma pfst3 [Finite αΓ] [Finite βΓ] [Finite γΓ] [Finite δΓ] :
    ComputableInPolyTime (encodeProdList (encodeProdList (encodeProdList ea eb) ec) ed) ea
      (fun q ↦ q.1.1.1) :=
  pfst.comp pfst2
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
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
private lemma pbitsId : ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) id :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
private lemma phbs : ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool)
    encodeBinaryNat := (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
private lemma pgraphBits : ComputableInPolyTime SimpleGraph.encodeFinGraph
    (id : List Bool → List Bool) SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
private lemma pnatListBits : ComputableInPolyTime encodeBinaryNatList
    (id : List Bool → List Bool) encodeBinaryNatList :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
private abbrev bitsEnc0 :=
  encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
private abbrev bitsEnc :=
  encodeProdList (encodeProdList bitsEnc0 unaryUnit) (id : List Bool → List Bool)
private lemma hajBits :
    ComputableInPolyTime bitsEnc encodeBool (fun q ↦ q.1.1.1.getD q.1.2 false) :=
  pgetD pfst3 (pfst.comp psnd)
private lemma hbjBits :
    ComputableInPolyTime bitsEnc encodeBool (fun q ↦ q.1.1.2.getD q.1.2 false) :=
  pgetD (pfst2.comp psnd) (pfst.comp psnd)
private lemma hcBits : ComputableInPolyTime bitsEnc encodeBool (fun q ↦ q.2.headD false) :=
  psnd.comp computableInPolyTime_list_headD
end PolyTimeHelpers

private lemma evalBits_append_singleton (xs : List Bool) (b : Bool) :
    evalBits (xs ++ [b]) = evalBits xs + (if b then 1 else 0) * 2 ^ xs.length := by
  induction xs with | nil => simp [evalBits] | cons _ _ ih =>
    simp only [List.cons_append, evalBits, ih, List.length_cons, pow_succ']; ring

private def bitsMaxLen (p : List Bool × List Bool) : ℕ :=
  if decide (p.1.length ≤ p.2.length) then p.2.length else p.1.length

private lemma bitsMaxLen_eq (a b : List Bool) : bitsMaxLen (a, b) = max a.length b.length := by
  dsimp only [bitsMaxLen]; split_ifs with h <;> simp at h ⊢ <;> omega

private lemma computableInPolyTime_bitsMaxLen :
    ComputableInPolyTime bitsEnc0 unaryUnit bitsMaxLen :=
  let hl := pfst.comp (computableInPolyTime_length (id : List Bool → List Bool))
  let hr := psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))
  ComputableInPolyTime.ite (ple hl hr) hr hl

private lemma computableInPolyTime_bitIter {init : List Bool × List Bool → List Bool}
    {step : ((List Bool × List Bool) × ℕ) × List Bool → List Bool}
    (hinit : ComputableInPolyTime bitsEnc0 (id : List Bool → List Bool) init)
    (hstep : ComputableInPolyTime bitsEnc (id : List Bool → List Bool) step)
    (p : Polynomial ℕ) (hlen : ∀ ab j, j ≤ bitsMaxLen ab →
      (iterUnary step init ab j).length ≤ p.eval (ab.1.length + ab.2.length)) :
    ComputableInPolyTime bitsEnc0 (id : List Bool → List Bool)
      (fun ab ↦ iterUnary step init ab (bitsMaxLen ab)) :=
  computableInPolyTime_bitsMaxLen.iterate_unary hinit hstep p fun ab j hj ↦ by
    simpa [length_encodeProdList] using hlen ab j hj

private def addBitsStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  let aj := q.1.1.1.getD q.1.2 false; let bj := q.1.1.2.getD q.1.2 false; let c := q.2.headD false
  ((aj && bj) || (aj && c) || (bj && c)) :: (!((!(aj == bj)) == c)) :: q.2.tail

private def addBits (a b : List Bool) : List Bool :=
  (iterUnary addBitsStep (fun _ ↦ [false]) (a, b) (bitsMaxLen (a, b))).reverse

private lemma iterUnary_addBitsStep_length (p : List Bool × List Bool) (k : ℕ) :
    (iterUnary addBitsStep (fun _ ↦ [false]) p k).length = k + 1 := by
  induction k with | zero => simp | succ k ih =>
    rw [iterUnary_succ]; cases h : iterUnary addBitsStep (fun _ ↦ [false]) p k with
    | nil => rw [h] at ih; simp at ih
    | cons _ _ =>
      rw [h] at ih; simp only [addBitsStep, List.tail_cons, List.length_cons] at ih ⊢; omega

private lemma addBits_props (a b : List Bool) :
    (addBits a b).length = max a.length b.length + 1 ∧
    evalBits (addBits a b) = evalBits a + evalBits b := by
  have hval : ∀ k, evalBits (iterUnary addBitsStep (fun _ ↦ [false]) (a, b) k).reverse =
      ∑ j ∈ Finset.range k,
        ((if a.getD j false then 1 else 0) + (if b.getD j false then 1 else 0)) * 2 ^ j := by
    intro k; induction k with | zero => simp [evalBits] | succ k ih =>
      rw [iterUnary_succ, Finset.sum_range_succ, ← ih]
      cases h : iterUnary addBitsStep (fun _ ↦ [false]) (a, b) k with
      | nil => have := iterUnary_addBitsStep_length (a, b) k; rw [h] at this; simp at this
      | cons c tl =>
        have htl : tl.length = k := by
          have := iterUnary_addBitsStep_length (a, b) k; rw [h] at this; simpa using this
        dsimp only [addBitsStep, List.headD_cons, List.tail_cons]
        have hr2 : ∀ cb sb : Bool, (cb :: sb :: tl).reverse = (tl.reverse ++ [sb]) ++ [cb] :=
          fun _ _ ↦ by simp [List.reverse_cons, List.append_assoc]
        rw [List.reverse_cons (a := c), hr2, evalBits_append_singleton, evalBits_append_singleton,
          evalBits_append_singleton]
        simp only [List.length_append, List.length_reverse, htl, List.length_singleton, pow_succ']
        have hf : ∀ aj bj : Bool,
            (if !((!(aj == bj)) == c) then 1 else 0) +
              2 * (if (aj && bj) || (aj && c) || (bj && c) then 1 else 0) =
            (if aj then 1 else 0) + (if bj then 1 else 0) + (if c then 1 else 0) :=
          fun aj bj ↦ by cases aj <;> cases bj <;> cases c <;> rfl
        have hlin := congrArg (· * 2 ^ k) (hf (a.getD k false) (b.getD k false)); linarith
  refine ⟨by simp [addBits, iterUnary_addBitsStep_length, bitsMaxLen_eq], ?_⟩
  rw [addBits, hval _, bitsMaxLen_eq,
    evalBits_eq_sum_range a (max a.length b.length) (Nat.le_max_left _ _),
    evalBits_eq_sum_range b (max a.length b.length) (Nat.le_max_right _ _),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma computableInPolyTime_addBits :
    ComputableInPolyTime bitsEnc0 (id : List Bool → List Bool) (fun p ↦ addBits p.1 p.2) := by
  have hstep : ComputableInPolyTime bitsEnc (id : List Bool → List Bool) addBitsStep :=
    ((((hajBits.and hbjBits).or (hajBits.and hcBits)).or (hbjBits.and hcBits)).prodMk
      ((((((hajBits.beq_bool hbjBits).not).beq_bool hcBits).not).prodMk
        (psnd.comp computableInPolyTime_list_tail)).comp
        computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
  exact ((computableInPolyTime_bitIter (pconst [false]) hstep (Polynomial.X + Polynomial.C 1)
    fun ab j hj ↦ by
      rw [iterUnary_addBitsStep_length]; simp only [Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]; rw [bitsMaxLen_eq] at hj; omega).comp
    computableInPolyTime_list_reverse).of_eq fun _ ↦ rfl

private def leBitsStep (q : ((List Bool × List Bool) × ℕ) × List Bool) : List Bool :=
  [if q.1.1.1.getD q.1.2 false == q.1.1.2.getD q.1.2 false then q.2.headD false
   else q.1.1.2.getD q.1.2 false]

private def leBits (a b : List Bool) : Bool :=
  (iterUnary leBitsStep (fun _ ↦ [true]) (a, b) (bitsMaxLen (a, b))).headD false

private lemma leBits_eq_decide (a b : List Bool) :
    leBits a b = decide (evalBits a ≤ evalBits b) := by
  let pref (xs : List Bool) (k : ℕ) :=
    ∑ j ∈ Finset.range k, (if xs.getD j false then 1 else 0) * 2 ^ j
  have hpref_lt : ∀ (xs : List Bool) (k : ℕ), pref xs k < 2 ^ k := fun xs k ↦ by
    induction k with | zero => simp [pref] | succ k ih =>
      rw [show pref xs (k + 1) = pref xs k + (if xs.getD k false then 1 else 0) * 2 ^ k from
        Finset.sum_range_succ _ k, pow_succ']
      cases xs.getD k false <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, one_mul] <;>
        omega
  have hinv : ∀ k, iterUnary leBitsStep (fun _ ↦ [true]) (a, b) k =
      [decide (pref a k ≤ pref b k)] := fun k ↦ by
    induction k with | zero => simp [pref] | succ k ih =>
      rw [iterUnary_succ, ih]; dsimp only [leBitsStep, List.headD_cons]
      have ha := hpref_lt a k; have hb := hpref_lt b k
      rw [show pref a (k + 1) = pref a k + (if a.getD k false then 1 else 0) * 2 ^ k from
        Finset.sum_range_succ _ k,
        show pref b (k + 1) = pref b k + (if b.getD k false then 1 else 0) * 2 ^ k from
        Finset.sum_range_succ _ k]
      cases haj : a.getD k false <;> cases hbj : b.getD k false
      · change [decide (pref a k ≤ pref b k)] =
          [decide (pref a k + 0 * 2 ^ k ≤ pref b k + 0 * 2 ^ k)]
        simp only [zero_mul, add_zero]
      · change [true] = [decide (pref a k + 0 * 2 ^ k ≤ pref b k + 1 * 2 ^ k)]
        simp only [zero_mul, one_mul, add_zero, List.cons.injEq, and_true]
        exact (decide_eq_true (by omega)).symm
      · change [false] = [decide (pref a k + 1 * 2 ^ k ≤ pref b k + 0 * 2 ^ k)]
        simp only [zero_mul, one_mul, add_zero, List.cons.injEq, and_true]
        exact (decide_eq_false (by omega)).symm
      · change [decide (pref a k ≤ pref b k)] =
          [decide (pref a k + 1 * 2 ^ k ≤ pref b k + 1 * 2 ^ k)]
        simp only [one_mul, List.cons.injEq, and_true]
        exact decide_eq_decide.mpr ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [leBits, hinv _, List.headD_cons, bitsMaxLen_eq]; congr 1
  rw [evalBits_eq_sum_range a _ (Nat.le_max_left _ _),
    evalBits_eq_sum_range b _ (Nat.le_max_right _ _)]

private lemma computableInPolyTime_leBits :
    ComputableInPolyTime bitsEnc0 encodeBool (fun p ↦ leBits p.1 p.2) := by
  have hstep : ComputableInPolyTime bitsEnc (id : List Bool → List Bool) leBitsStep :=
    (ComputableInPolyTime.ite (hajBits.beq_bool hbjBits) hcBits hbjBits).comp
      computableInPolyTime_list_encodeBool_to_list
  have hlen : ∀ ab j, (iterUnary leBitsStep (fun _ ↦ [true]) ab j).length = 1 := fun _ j ↦ by
    induction j with | zero => simp | succ _ _ => rw [iterUnary_succ]; rfl
  exact ((computableInPolyTime_bitIter (pconst [true]) hstep (Polynomial.C 1) fun ab j _ ↦ by
    rw [hlen]; simp).comp computableInPolyTime_list_headD).of_eq fun _ ↦ rfl

private def eqBits (a b : List Bool) : Bool := leBits a b && leBits b a

private lemma eqBits_encodeBinaryNat (x y : ℕ) :
    eqBits (encodeBinaryNat x) (encodeBinaryNat y) = decide (x = y) := by
  simp only [eqBits, leBits_eq_decide, evalBits_encodeBinaryNat]
  by_cases h : x = y <;> simp [h]; omega

private lemma computableInPolyTime_eqBits :
    ComputableInPolyTime bitsEnc0 encodeBool (fun p ↦ eqBits p.1 p.2) :=
  computableInPolyTime_leBits.and ((psnd.prodMk pfst).comp computableInPolyTime_leBits)

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | _ :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith),
      show (k + 1) * m + j - (f _).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]; simp [i.2, j.2]

private lemma natList_props (I : DPCPPricingInstance) :
    I.natList.getD 0 0 = I.numP ∧ I.natList.getD 1 0 = I.numQ ∧
    I.natList.getD 2 0 = I.denomPred ∧ I.natList.getD 3 0 = I.pool.length ∧
    (∀ v : Fin I.numVertices, I.natList.getD (4 + v.1) 0 = (I.pIdx v).1) ∧
    (∀ v : Fin I.numVertices, I.natList.getD (4 + I.numVertices + v.1) 0 = (I.qIdx v).1) ∧
    (∀ i : Fin I.numP, I.natList.getD (4 + 2 * I.numVertices + i.1) 0 = I.gammaNum i) ∧
    (∀ j : Fin I.numQ, I.natList.getD (4 + 2 * I.numVertices + I.numP + j.1) 0 = I.muNum j) ∧
    (∀ (r : ℕ) (hr : r < I.pool.length),
      I.natList.getD (4 + 2 * I.numVertices + I.numP + I.numQ + r) 0 =
        finsetBitmask I.pool[r]) := by
  let hdr := [I.numP, I.numQ, I.denomPred, I.pool.length]
  let pL := List.ofFn fun u : Fin I.numVertices ↦ (I.pIdx u).1
  let qL := List.ofFn fun u : Fin I.numVertices ↦ (I.qIdx u).1
  let gL := List.ofFn I.gammaNum; let mL := List.ofFn I.muNum; let poolL := I.pool.map finsetBitmask
  have hmid : ∀ (pre mid post : List ℕ) (k : ℕ) (hk : k < mid.length),
      (pre ++ mid ++ post).getD (pre.length + k) 0 = mid[k] := fun pre mid post k hk ↦ by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_right (Nat.le_add_right _ _)]
    simp [List.getElem?_eq_getElem hk]
  have h1 : (hdr ++ pL).length = 4 + I.numVertices := by simp [hdr, pL]; omega
  have h2 : (hdr ++ pL ++ qL).length = 4 + 2 * I.numVertices := by simp [hdr, pL, qL]; omega
  have h3 : (hdr ++ pL ++ qL ++ gL).length = 4 + 2 * I.numVertices + I.numP := by
    simp [hdr, pL, qL, gL]; omega
  have h4 : (hdr ++ pL ++ qL ++ gL ++ mL).length =
      4 + 2 * I.numVertices + I.numP + I.numQ := by simp [hdr, pL, qL, gL, mL]; omega
  refine ⟨rfl, rfl, rfl, rfl,
    fun v ↦ by
      have h := hmid hdr pL (qL ++ gL ++ mL ++ poolL) v.1 (by simp [pL, v.2])
      simpa [DPCPPricingInstance.natList, List.append_assoc, hdr, pL, qL, gL, mL, poolL] using h,
    fun v ↦ by
      have h := hmid (hdr ++ pL) qL (gL ++ mL ++ poolL) v.1 (by simp [qL, v.2])
      rw [h1] at h
      simpa [DPCPPricingInstance.natList, List.append_assoc, hdr, pL, qL, gL, mL, poolL] using h,
    fun i ↦ by
      have h := hmid (hdr ++ pL ++ qL) gL (mL ++ poolL) i.1 (by simp [gL, i.2])
      rw [h2] at h
      simpa [DPCPPricingInstance.natList, List.append_assoc, hdr, pL, qL, gL, mL, poolL] using h,
    fun j ↦ by
      have h := hmid (hdr ++ pL ++ qL ++ gL) mL poolL j.1 (by simp [mL, j.2])
      rw [h3] at h
      simpa [DPCPPricingInstance.natList, List.append_assoc, hdr, pL, qL, gL, mL, poolL] using h,
    fun r hr ↦ by
      have h := hmid (hdr ++ pL ++ qL ++ gL ++ mL) poolL [] r (by simp [poolL, hr])
      rw [h4] at h
      simpa [DPCPPricingInstance.natList, List.append_assoc, hdr, pL, qL, gL, mL, poolL] using h⟩

private lemma computableInPolyTime_toFinGraph_dpcpPricing :
    ComputableInPolyTime encodeDPCPPricing SimpleGraph.encodeFinGraph
      DPCPPricingInstance.toFinGraph :=
  (computableInPolyTime_filterMap (Sum.getLeft? : Bool ⊕ Bool → Option Bool)).reencode fun I ↦ by
    simp [encodeDPCPPricing_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]

private lemma computableInPolyTime_numVertices_dpcpPricing :
    ComputableInPolyTime encodeDPCPPricing unaryUnit DPCPPricingInstance.numVertices :=
  (computableInPolyTime_toFinGraph_dpcpPricing.comp
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, DPCPPricingInstance.toFinGraph_fst, Nat.sqrt_eq]

private lemma computableInPolyTime_natList_dpcpPricing :
    ComputableInPolyTime encodeDPCPPricing encodeBinaryNatList DPCPPricingInstance.natList :=
  (computableInPolyTime_filterMap (Sum.getRight? : Bool ⊕ Bool → Option Bool)).reencode fun I ↦ by
    simp [encodeDPCPPricing_apply, List.filterMap_append, List.filterMap_map, Function.comp_def]

private lemma computableInPolyTime_getEntryBits_dpcpPricing :
    ComputableInPolyTime (encodeProdList encodeDPCPPricing unaryUnit)
      (id : List Bool → List Bool) (fun p ↦ encodeBinaryNat (p.1.natList.getD p.2 0)) :=
  (((pfst.comp computableInPolyTime_natList_dpcpPricing).prodMk psnd).comp
    computableInPolyTime_getD_encodeBinaryNatList).comp phbs

private lemma length_encodeBinaryNat_le_natList (ds : List ℕ) (k : ℕ) :
    (encodeBinaryNat (ds.getD k 0)).length ≤ (encodeBinaryNatList ds).length := by
  induction ds generalizing k with
  | nil => simp
  | cons d ds ih =>
    have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length :=
      fun bs ↦ by induction bs with | nil => rfl | cons _ _ _ => simp; omega
    cases k with
    | zero =>
      rw [List.getD_cons_zero, encodeBinaryNatList_cons, List.length_append, List.length_append,
        hfm]; simp; omega
    | succ k' =>
      rw [List.getD_cons_succ, encodeBinaryNatList_cons, List.length_append, List.length_append]
      have := ih k'; omega

private def partSumStep (idxOff valOff : DPCPPricingInstance → ℕ)
    (q : ((DPCPPricingInstance × List Bool) × ℕ) × List Bool) : List Bool :=
  let I := q.1.1.1; let w := q.1.1.2; let k := q.1.2
  if (List.range I.numVertices).any fun v ↦
      w.getD v false &&
        eqBits (encodeBinaryNat (I.natList.getD (idxOff I + v) 0)) (encodeBinaryNat k) then
    addBits q.2 (encodeBinaryNat (I.natList.getD (valOff I + k) 0))
  else q.2

private lemma partSumStep_length_le (idxOff valOff : DPCPPricingInstance → ℕ)
    (I : DPCPPricingInstance) (w : List Bool) (k : ℕ) :
    (iterUnary (partSumStep idxOff valOff) (fun _ ↦ []) (I, w) k).length ≤
      (encodeBinaryNatList I.natList).length + k := by
  induction k with | zero => simp | succ k ih =>
    rw [iterUnary_succ]; dsimp only [partSumStep]; split_ifs
    · rw [(addBits_props _ _).1]; have := length_encodeBinaryNat_le_natList I.natList (valOff I + k)
      omega
    · omega

private lemma partSumStep_evalBits (idxOff valOff : DPCPPricingInstance → ℕ)
    (I : DPCPPricingInstance) (w : List Bool) (M : ℕ) (fIdx : Fin I.numVertices → Fin M)
    (fVal : Fin M → ℕ) (hMB : M ≤ (encodeBinaryNatList I.natList).length)
    (hIdx : ∀ v : Fin I.numVertices, I.natList.getD (idxOff I + v.1) 0 = (fIdx v).1)
    (hVal : ∀ i : Fin M, I.natList.getD (valOff I + i.1) 0 = fVal i) :
    evalBits (iterUnary (partSumStep idxOff valOff) (fun _ ↦ []) (I, w)
      (encodeBinaryNatList I.natList).length) =
      ∑ i ∈ ((Finset.univ : Finset (Fin I.numVertices)).filter
        (fun v ↦ w.getD v.1 false = true)).image fIdx, fVal i := by
  have hval : ∀ k, evalBits (iterUnary (partSumStep idxOff valOff) (fun _ ↦ []) (I, w) k) =
      ∑ i ∈ Finset.range k, if hi : i < M then
          (if ∃ v : Fin I.numVertices, w.getD v.1 false = true ∧ fIdx v = ⟨i, hi⟩ then
            fVal ⟨i, hi⟩ else 0) else 0 := by
    intro k; induction k with | zero => simp [evalBits] | succ k ih =>
      rw [iterUnary_succ, Finset.sum_range_succ]; dsimp only [partSumStep]
      by_cases hex : ∃ (hk : k < M) (v : Fin I.numVertices),
          w.getD v.1 false = true ∧ fIdx v = ⟨k, hk⟩
      · obtain ⟨hk, v, hwv, hfv⟩ := hex
        have hany : ((List.range I.numVertices).any fun v ↦ w.getD v false &&
            eqBits (encodeBinaryNat (I.natList.getD (idxOff I + v) 0)) (encodeBinaryNat k)) =
            true := List.any_eq_true.mpr ⟨v.1, List.mem_range.mpr v.2, by
          simp only [Bool.and_eq_true, eqBits_encodeBinaryNat, decide_eq_true_eq]
          exact ⟨hwv, by rw [hIdx v, Fin.ext_iff.mp hfv]⟩⟩
        rw [hany, ite_eq_left rfl, dite_eq_left hk, ite_eq_left ⟨v, hwv, hfv⟩,
          (addBits_props _ _).2, ih, hVal ⟨k, hk⟩, evalBits_encodeBinaryNat]
      · have hany : ((List.range I.numVertices).any fun v ↦ w.getD v false &&
            eqBits (encodeBinaryNat (I.natList.getD (idxOff I + v) 0)) (encodeBinaryNat k)) =
            false := Bool.eq_false_iff.mpr fun h ↦ by
          obtain ⟨v, hv, hvb⟩ := List.any_eq_true.mp h; have hvlt := List.mem_range.mp hv
          simp only [Bool.and_eq_true, hIdx ⟨v, hvlt⟩, eqBits_encodeBinaryNat,
            decide_eq_true_eq] at hvb
          have hfk : (fIdx ⟨v, hvlt⟩).1 = k := hvb.2
          exact hex ⟨hfk ▸ (fIdx ⟨v, hvlt⟩).2, ⟨v, hvlt⟩, hvb.1, Fin.ext hfk⟩
        rw [hany, ite_eq_right Bool.false_ne_true, ih]
        split_ifs with hk h2; · exact False.elim (hex ⟨hk, h2⟩)
        all_goals omega
  have hsumM : (∑ i ∈ Finset.range (encodeBinaryNatList I.natList).length,
      if hi : i < M then
        (if ∃ v : Fin I.numVertices, w.getD v.1 false = true ∧ fIdx v = ⟨i, hi⟩ then
          fVal ⟨i, hi⟩ else 0) else 0) =
      ∑ i ∈ Finset.range M,
        if hi : i < M then
          (if ∃ v : Fin I.numVertices, w.getD v.1 false = true ∧ fIdx v = ⟨i, hi⟩ then
            fVal ⟨i, hi⟩ else 0) else 0 :=
    (Finset.sum_subset (Finset.range_mono hMB) fun i _ hi ↦ by
      simp only [Finset.mem_range, not_lt] at hi; simp [hi]).symm
  rw [hval _, hsumM, ← Fin.sum_univ_eq_sum_range]
  have himg : (((Finset.univ : Finset (Fin I.numVertices)).filter
      (fun v ↦ w.getD v.1 false = true)).image fIdx) = (Finset.univ : Finset (Fin M)).filter
        (fun i ↦ ∃ v : Fin I.numVertices, w.getD v.1 false = true ∧ fIdx v = i) := by ext i; simp
  rw [himg, Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

private lemma computableInPolyTime_partSum (idxOff valOff : DPCPPricingInstance → ℕ)
    (hidxOff : ComputableInPolyTime encodeDPCPPricing unaryUnit idxOff)
    (hvalOff : ComputableInPolyTime encodeDPCPPricing unaryUnit valOff) :
    ComputableInPolyTime (encodeProdList encodeDPCPPricing (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p ↦ iterUnary (partSumStep idxOff valOff) (fun _ ↦ []) p
        (encodeBinaryNatList p.1.natList).length) := by
  let enc := encodeProdList encodeDPCPPricing (id : List Bool → List Bool)
  let encStep := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  have hI_s : ComputableInPolyTime encStep encodeDPCPPricing (fun q ↦ q.1.1.1) := pfst3
  have hI_sv : ComputableInPolyTime (encodeProdList encStep unaryUnit) encodeDPCPPricing
      (fun q ↦ q.1.1.1.1) := pfst.comp hI_s
  have hidxBits := (hI_sv.prodMk (padd (hI_sv.comp hidxOff) psnd)).comp
    computableInPolyTime_getEntryBits_dpcpPricing
  have hcond := (hI_s.comp computableInPolyTime_numVertices_dpcpPricing).exists_lt (ea := encStep)
    ((pgetD (pfst.comp (pfst2.comp psnd)) psnd).and ((hidxBits.prodMk
      (((pfst2.comp psnd).comp computableInPolyTime_unary_to_encodeBinaryNat).comp phbs)).comp
      computableInPolyTime_eqBits))
  have hvalBits := (hI_s.prodMk (padd (hI_s.comp hvalOff) (pfst.comp psnd))).comp
    computableInPolyTime_getEntryBits_dpcpPricing
  have hstep := ComputableInPolyTime.ite hcond
    ((psnd.prodMk hvalBits).comp computableInPolyTime_addBits) psnd
  have hB : ComputableInPolyTime enc unaryUnit
      (fun p ↦ (encodeBinaryNatList p.1.natList).length) :=
    (pfst.comp (computableInPolyTime_natList_dpcpPricing.comp pnatListBits)).comp
      (computableInPolyTime_length (id : List Bool → List Bool))
  exact hB.iterate_unary (pconst []) hstep (Polynomial.C 2 * Polynomial.X)
    fun ⟨I, w⟩ k hk ↦ by
      dsimp only at hk
      have hl := partSumStep_length_le idxOff valOff I w k
      rw [show (enc (I, w)).length = (encodeDPCPPricing I).length + w.length from
          length_encodeProdList _ _ (I, w), length_encodeDPCPPricing]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega

private lemma indep_iff_adj_bit_chk (G : SimpleGraph.FinGraph) (w : List Bool) :
    (∀ u < G.1, ∀ v < G.1,
      ((SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false = false ∨ w.getD u false = false) ∨
        w.getD v false = false) ↔
    G.2.IsIndepSet ((Finset.univ.filter fun u : Fin G.1 ↦ w.getD u.1 false = true) :
      Set (Fin G.1)) := by
  let _ := Classical.decRel G.2.Adj; constructor
  · intro h u hu v hv _ hadj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have hbit := encodeFinGraph_getD_entry G u v
    rcases h u.1 u.2 v.1 v.2 with (h1 | h2) | h3 <;> simp_all
  · intro hind u hu v hv
    by_cases hadj : G.2.Adj ⟨u, hu⟩ ⟨v, hv⟩
    · by_cases hwu : w.getD u false = true <;> by_cases hwv : w.getD v false = true
      · exact False.elim (hind (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩) (G.2.ne_of_adj hadj) hadj)
      · exact Or.inr (Bool.eq_false_iff.mpr hwv)
      · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hwu))
      · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hwu))
    · have hbit := encodeFinGraph_getD_entry G ⟨u, hu⟩ ⟨v, hv⟩
      change (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false = decide (G.2.Adj _ _) at hbit
      exact Or.inl (Or.inl (by rw [hbit, decide_eq_false hadj]))

private lemma natList_counts_le_bits (I : DPCPPricingInstance) :
    I.numP ≤ (encodeBinaryNatList I.natList).length ∧
    I.numQ ≤ (encodeBinaryNatList I.natList).length ∧
    I.pool.length ≤ (encodeBinaryNatList I.natList).length := by
  have hlen : I.natList.length = 4 + 2 * I.numVertices + I.numP + I.numQ + I.pool.length := by
    simp [DPCPPricingInstance.natList]; omega
  have hle := length_le_length_encodeBinaryNatList I.natList; omega

private lemma not_mem_pool_iff_bit_chk (I : DPCPPricingInstance) (w : List Bool) :
    (∀ r < (encodeBinaryNatList I.natList).length,
      (I.pool.length ≤ r) ∨ ∃ u < I.numVertices,
        (w.getD u false ==
          (encodeBinaryNat (I.natList.getD (4 + 2 * I.numVertices + I.numP + I.numQ + r) 0)).getD u
            false) = false) ↔
    ((Finset.univ : Finset (Fin I.numVertices)).filter fun u ↦ w.getD u.1 false = true) ∉
      I.pool := by
  let S := (Finset.univ : Finset (Fin I.numVertices)).filter fun u ↦ w.getD u.1 false = true
  have hlen_pool := (natList_counts_le_bits I).2.2
  constructor
  · intro h hmem; obtain ⟨r, hr, hSr⟩ := List.mem_iff_getElem.mp hmem
    rcases h r (hr.trans_le hlen_pool) with hge | ⟨u, hu, hne⟩
    · omega
    · rw [(natList_props I).2.2.2.2.2.2.2.2 r hr, ← testBit_evalBits (encodeBinaryNat _) u,
        evalBits_encodeBinaryNat, testBit_finsetBitmask (v := ⟨u, hu⟩), hSr] at hne
      have hmemS : (⟨u, hu⟩ : Fin I.numVertices) ∈ S ↔ w.getD u false = true := by simp [S]
      cases hwu : w.getD u false <;> simp_all
  · intro hpool r _; by_cases hr : r < I.pool.length
    · refine Or.inr ?_
      have hne : S ≠ I.pool[r] := fun heq ↦
        hpool (by dsimp only [S] at heq; rw [heq]; exact List.getElem_mem hr)
      obtain ⟨u, hu_iff⟩ : ∃ u : Fin I.numVertices, ¬ (u ∈ S ↔ u ∈ I.pool[r]) := by
        by_contra hall; push Not at hall; exact hne (Finset.ext hall)
      refine ⟨u.1, u.2, ?_⟩
      rw [(natList_props I).2.2.2.2.2.2.2.2 r hr, ← testBit_evalBits (encodeBinaryNat _) u.1,
        evalBits_encodeBinaryNat, testBit_finsetBitmask]
      have hmemS : u ∈ S ↔ w.getD u.1 false = true := by simp [S]
      cases hwu : w.getD u.1 false <;> by_cases huP : u ∈ I.pool[r] <;> simp_all
    · exact Or.inl (by omega)

private lemma countP_range_lt : ∀ (m k : ℕ), k ≤ m →
    (List.range m).countP (fun i ↦ decide (i < k)) = k
  | 0, k, hk => by simp [show k = 0 by omega]
  | m + 1, k, hk => by
    by_cases h : k ≤ m
    · simp [List.range_succ, List.countP_append, countP_range_lt m k h, show ¬ m < k by omega]
    · obtain rfl : k = m + 1 := by omega
      rw [List.countP_eq_length.mpr fun i hi ↦ by
        simp only [List.mem_range] at hi; simp [hi], List.length_range]

private lemma computableInPolyTime_binToUnaryBounded {α : Type} {ea : α → List (Bool ⊕ Bool)}
    {f B : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hB : ComputableInPolyTime ea unaryUnit B) (hle : ∀ a, f a ≤ B a) :
    ComputableInPolyTime ea unaryUnit f := by
  let enc := encodeProdList ea unaryUnit
  have hpred : ComputableInPolyTime enc encodeBool (fun q : α × ℕ ↦
      leBits (encodeBinaryNat (q.2 + 1)) (encodeBinaryNat (f q.1))) :=
    ((((psnd.comp computableInPolyTime_succ_unary).comp
      computableInPolyTime_unary_to_encodeBinaryNat).comp phbs).prodMk
      (pfst.comp (hf.comp phbs))).comp computableInPolyTime_leBits
  refine (hB.count_lt hpred).of_eq fun a ↦ ?_
  have h1 : (fun k ↦ leBits (encodeBinaryNat (k + 1)) (encodeBinaryNat (f a))) =
      (fun k ↦ decide (k < f a)) := funext fun k ↦ by
    rw [leBits_eq_decide, evalBits_encodeBinaryNat, evalBits_encodeBinaryNat]
    by_cases h : k < f a <;> simp [h]
  rw [h1, ← List.countP_eq_length_filter]; exact countP_range_lt (B a) (f a) (hle a)

/-- The DPCP pricing decision problem belongs to `InNP encodeDPCPPricing`. -/
theorem dpcpPricingLanguage_inNP : InNP encodeDPCPPricing dpcpPricingLanguage := by
  have hn0 := computableInPolyTime_numVertices_dpcpPricing
  let enc := encodeProdList encodeDPCPPricing (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit; let encUV := encodeProdList encU unaryUnit
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ SimpleGraph.encodeFinGraph p.1.toFinGraph) :=
    (pfst.comp computableInPolyTime_toFinGraph_dpcpPricing).comp pgraphBits
  have hB0 : ComputableInPolyTime encodeDPCPPricing unaryUnit
      (fun I ↦ (encodeBinaryNatList I.natList).length) :=
    (computableInPolyTime_natList_dpcpPricing.comp pnatListBits).comp
      (computableInPolyTime_length (id : List Bool → List Bool))
  have hB : ComputableInPolyTime enc unaryUnit
      (fun p ↦ (encodeBinaryNatList p.1.natList).length) := pfst.comp hB0
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.numVertices) := pfst.comp hn0
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hadjUV := pgetD (pfst2.comp hbits) (padd (pmul (pfst.comp psnd) (pfst2.comp hn)) psnd)
  have hchkIndep := hn.forall_lt ((pfst.comp hn).forall_lt (ea := encU)
    (((hadjUV.and (pgetD (pfst2.comp hw) (pfst.comp psnd))).and
      (pgetD (pfst2.comp hw) psnd)).not))
  have hdr0 (k : ℕ) (hk : ∀ I : DPCPPricingInstance, I.natList.getD k 0 ≤
      (encodeBinaryNatList I.natList).length) :
      ComputableInPolyTime encodeDPCPPricing unaryUnit (fun I ↦ I.natList.getD k 0) :=
    computableInPolyTime_binToUnaryBounded
      ((computableInPolyTime_natList_dpcpPricing.prodMk (pconst k)).comp
        computableInPolyTime_getD_encodeBinaryNatList) hB0 hk
  have hnumP0 := hdr0 0 fun I ↦ by rw [(natList_props I).1]; exact (natList_counts_le_bits I).1
  have hnumQ0 := hdr0 1 fun I ↦ by rw [(natList_props I).2.1]; exact (natList_counts_le_bits I).2.1
  have hpbsUV : ComputableInPolyTime encUV (id : List Bool → List Bool)
      (fun z ↦ encodeBinaryNat (z.1.1.1.natList.getD
        (4 + 2 * z.1.1.1.numVertices + z.1.1.1.natList.getD 0 0 +
          z.1.1.1.natList.getD 1 0 + z.1.2) 0)) :=
    (pfst3.prodMk (padd (padd (padd (padd (pconst 4) (pmul (pconst 2) (pfst3.comp hn0)))
      (pfst3.comp hnumP0)) (pfst3.comp hnumQ0)) (pfst.comp psnd))).comp
      computableInPolyTime_getEntryBits_dpcpPricing
  have hchkPool := hB.forall_lt
    (((((pfst2.prodMk (pconst 3)).comp computableInPolyTime_getEntryBits_dpcpPricing).prodMk
      ((psnd.comp computableInPolyTime_unary_to_encodeBinaryNat).comp phbs)).comp
      computableInPolyTime_leBits).or
      ((pfst.comp hn).exists_lt (ea := encU)
        (((pgetD (pfst2.comp hw) psnd).beq_bool (pgetD hpbsUV psnd)).not)))
  have hsumGamma := computableInPolyTime_partSum (fun _ ↦ 4) (fun I ↦ 4 + 2 * I.numVertices)
    (pconst 4) (padd (pconst 4) (pmul (pconst 2) hn0))
  have hsumMu := computableInPolyTime_partSum (fun I ↦ 4 + I.numVertices)
    (fun I ↦ 4 + 2 * I.numVertices + I.natList.getD 0 0) (padd (pconst 4) hn0)
    (padd (padd (pconst 4) (pmul (pconst 2) hn0)) hnumP0)
  have hdenomBits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p ↦ encodeBinaryNat (p.1.natList.getD 2 0)) :=
    (pfst.prodMk (pconst 2)).comp computableInPolyTime_getEntryBits_dpcpPricing
  have hchkCost := ((((hdenomBits.prodMk (pconst [false, true])).comp
    computableInPolyTime_addBits).prodMk hsumMu).comp computableInPolyTime_addBits).prodMk
    hsumGamma |>.comp computableInPolyTime_leBits
  have hchkLen := ple hn (hw.comp (computableInPolyTime_length (id : List Bool → List Bool)))
  refine inNP_iff.mpr ⟨Polynomial.X, _, (((hchkLen.and hchkIndep).and hchkPool).and hchkCost),
    fun I ↦ ?_⟩
  have hp := natList_props I
  have hmuVal : ∀ j : Fin I.numQ,
      I.natList.getD (4 + 2 * I.numVertices + I.natList.getD 0 0 + j.1) 0 = I.muNum j :=
    fun j ↦ by rw [hp.1]; exact hp.2.2.2.2.2.2.2.1 j
  have hcost_eq (w : List Bool) :
      (evalBits (iterUnary (partSumStep (fun _ ↦ 4) (fun I ↦ 4 + 2 * I.numVertices))
        (fun _ ↦ []) (I, w) (encodeBinaryNatList I.natList).length) =
        ∑ i ∈ ((Finset.univ : Finset (Fin I.numVertices)).filter
          (fun v ↦ w.getD v.1 false = true)).image I.pIdx, I.gammaNum i) ∧
      (evalBits (iterUnary (partSumStep (fun I ↦ 4 + I.numVertices)
          (fun I ↦ 4 + 2 * I.numVertices + I.natList.getD 0 0)) (fun _ ↦ []) (I, w)
        (encodeBinaryNatList I.natList).length) =
        ∑ j ∈ ((Finset.univ : Finset (Fin I.numVertices)).filter
          (fun v ↦ w.getD v.1 false = true)).image I.qIdx, I.muNum j) :=
    ⟨partSumStep_evalBits _ _ I w I.numP I.pIdx I.gammaNum (natList_counts_le_bits I).1
      hp.2.2.2.2.1 hp.2.2.2.2.2.2.1,
     partSumStep_evalBits _ _ I w I.numQ I.qIdx I.muNum (natList_counts_le_bits I).2.1
      hp.2.2.2.2.2.1 hmuVal⟩
  simp only [dpcpPricingLanguage_def, Set.mem_ofPred_eq, Polynomial.eval_X, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range,
    Bool.not_eq_true', Bool.and_eq_false_iff, Function.comp_apply, leBits_eq_decide,
    (addBits_props _ _).2, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, evalBits_encodeBinaryNat]
  have htwo : evalBits [false, true] = 2 := rfl; rw [htwo]
  constructor
  · rintro ⟨S, hs, hpool, hlt⟩
    let w : List Bool := (List.finRange I.numVertices).map fun u ↦ decide (u ∈ S)
    have hw_len : w.length = I.numVertices := by simp [w]
    have hle_enc : w.length ≤ (encodeDPCPPricing I).length := by
      rw [hw_len, length_encodeDPCPPricing]; have := Nat.le_mul_self I.numVertices; omega
    have hflt : ((Finset.univ : Finset (Fin I.numVertices)).filter
        fun u ↦ w.getD u.1 false = true) = S := by
      ext u; simp [w, List.getD_eq_getElem?_getD]
    refine ⟨w, hle_enc,
      ⟨⟨hw_len.ge, (indep_iff_adj_bit_chk ⟨I.numVertices, I.graph⟩ w).mpr (by rw [hflt]; exact hs)⟩,
        (not_mem_pool_iff_bit_chk I w).mpr (by rw [hflt]; exact hpool)⟩, ?_⟩
    rw [(hcost_eq w).1, (hcost_eq w).2, hflt]; omega
  · rintro ⟨w, _, ⟨⟨_, hindep⟩, hpool⟩, hcost⟩
    let S : Finset (Fin I.numVertices) :=
      Finset.univ.filter fun u ↦ w.getD u.1 false = true
    have hcost1 : evalBits (iterUnary (partSumStep (fun _ ↦ 4) (fun I ↦ 4 + 2 * I.numVertices))
        (fun _ ↦ []) (I, w) (encodeBinaryNatList I.natList).length) =
        ∑ i ∈ S.image I.pIdx, I.gammaNum i :=
      (hcost_eq w).1.trans (by congr 2)
    have hcost2 : evalBits (iterUnary (partSumStep (fun I ↦ 4 + I.numVertices)
        (fun I ↦ 4 + 2 * I.numVertices + I.natList.getD 0 0)) (fun _ ↦ []) (I, w)
        (encodeBinaryNatList I.natList).length) =
        ∑ j ∈ S.image I.qIdx, I.muNum j :=
      (hcost_eq w).2.trans (by congr 2)
    refine ⟨S, (indep_iff_adj_bit_chk ⟨I.numVertices, I.graph⟩ w).mp hindep,
      (not_mem_pool_iff_bit_chk I w).mp hpool, ?_⟩
    rw [hcost1, hcost2] at hcost; omega

/-! ### 3. Polynomial-Time Karp Reduction from WSSP and `IsNPComplete` -/

private def decBits : List Bool → List Bool
  | [] => []
  | true :: [] => []
  | true :: b :: bs => false :: b :: bs
  | false :: bs => true :: decBits bs

private lemma decBits_encodeBinaryNat (m : ℕ) :
    decBits (encodeBinaryNat m) = encodeBinaryNat (m - 1) := by
  induction m using Nat.strong_induction_on with | ind m ih =>
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [decBits]
  · rcases eq_or_ne m 1 with rfl | hm1
    · rw [encodeBinaryNat_eq_cons_of_ne_zero 1 (by decide)]; simp [decBits]
    · rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · rw [encodeBinaryNat_eq_cons_of_ne_zero (2 * k) hm0, show (2 * k) % 2 = 0 by omega,
          show (2 * k) / 2 = k by omega]
        change decBits (false :: encodeBinaryNat k) = encodeBinaryNat (2 * k - 1)
        rw [decBits, ih k (by omega), show 2 * k - 1 = 2 * (k - 1) + 1 by omega,
          encodeBinaryNat_eq_cons_of_ne_zero (2 * (k - 1) + 1) (by omega),
          show (2 * (k - 1) + 1) % 2 = 1 by omega,
          show (2 * (k - 1) + 1) / 2 = k - 1 by omega]; rfl
      · have hne : encodeBinaryNat k ≠ [] := fun h ↦
          (by omega : k ≠ 0) (encodeBinaryNat_injective (h.trans encodeBinaryNat_zero.symm))
        rw [encodeBinaryNat_eq_cons_of_ne_zero (2 * k + 1) hm0, show (2 * k + 1) % 2 = 1 by omega,
          show (2 * k + 1) / 2 = k by omega]
        cases hk : encodeBinaryNat k with
        | nil => exact False.elim (hne hk)
        | cons b bs =>
          change decBits (true :: b :: bs) = encodeBinaryNat (2 * k)
          rw [decBits, encodeBinaryNat_eq_cons_of_ne_zero (2 * k) (by omega),
            show (2 * k) % 2 = 0 by omega, show (2 * k) / 2 = k by omega, hk]; rfl

private def decCell (p : List Bool × ℕ) : List Bool :=
  if (List.range p.2).any (fun j ↦ p.1.getD j false) then [p.1.getD p.2 false]
  else if p.1.getD p.2 false then (if decide (p.2 + 1 < p.1.length) then [false] else [])
  else [true]

private def decBitsFlat (bs : List Bool) : List Bool :=
  (List.range bs.length).flatMap fun i ↦ decCell (bs, i)

private lemma flatMap_range_getD : ∀ (xs : List Bool),
    (List.range xs.length).flatMap (fun j ↦ [xs.getD j false]) = xs
  | [] => rfl
  | x :: xs => by
    simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.getD_cons_zero, List.getD_cons_succ, flatMap_range_getD xs, List.singleton_append]

private lemma decBitsFlat_eq_decBits : ∀ (bs : List Bool), decBitsFlat bs = decBits bs
  | [] => rfl
  | true :: [] => rfl
  | true :: b :: xs => by
    rw [decBitsFlat, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have hcell : ∀ j, decCell (true :: b :: xs, j + 1) = [(b :: xs).getD j false] := fun j ↦ by
      dsimp only [decCell]
      rw [List.range_succ_eq_map, List.any_cons, List.getD_cons_zero, Bool.true_or,
        ite_eq_left rfl, List.getD_cons_succ]
    simp only [hcell, flatMap_range_getD]; rfl
  | false :: xs => by
    rw [decBitsFlat, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have hcell : ∀ j, decCell (false :: xs, j + 1) = decCell (xs, j) := fun j ↦ by
      dsimp only [decCell]
      rw [List.range_succ_eq_map, List.any_cons, List.any_map, List.getD_cons_zero, Bool.false_or]
      simp [Function.comp_def]
    simp only [hcell]
    change decCell (false :: xs, 0) ++ decBitsFlat xs = decBits (false :: xs)
    rw [decBitsFlat_eq_decBits xs]; rfl

private lemma computableInPolyTime_decBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) decBits := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hlen := computableInPolyTime_length (id : List Bool → List Bool)
  have hseen : ComputableInPolyTime enc encodeBool
      (fun p : List Bool × ℕ ↦ (List.range p.2).any (fun j ↦ p.1.getD j false)) :=
    psnd.exists_lt (pgetD (pfst.comp pfst) psnd)
  have hbit : ComputableInPolyTime enc encodeBool (fun p : List Bool × ℕ ↦ p.1.getD p.2 false) :=
    pgetD pfst psnd
  have hlt : ComputableInPolyTime enc encodeBool
      (fun p : List Bool × ℕ ↦ decide (p.2 + 1 < p.1.length)) :=
    ((ple (pfst.comp hlen) (padd psnd (pconst 1))).not).of_eq fun ⟨bs, i⟩ ↦ by
      dsimp only [Function.comp_apply]
      by_cases h : bs.length ≤ i + 1
      · simp [h]
      · simp [h, show i + 1 < bs.length by omega]
  have hcell : ComputableInPolyTime enc (id : List Bool → List Bool) decCell :=
    ComputableInPolyTime.ite hseen (hbit.comp computableInPolyTime_list_encodeBool_to_list)
      (ComputableInPolyTime.ite hbit
        (ComputableInPolyTime.ite hlt (pconst [false]) (pconst [])) (pconst [true]))
  exact (hlen.build_flatMap_bool hcell).of_eq decBitsFlat_eq_decBits

private def doubleBits (bs : List Bool) : List Bool :=
  if decide (bs.length = 0) then [] else false :: bs

private lemma doubleBits_encodeBinaryNat (m : ℕ) :
    doubleBits (encodeBinaryNat m) = encodeBinaryNat (2 * m) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [doubleBits]
  · have hlen : (encodeBinaryNat m).length ≠ 0 := fun h0 ↦
      hm0 (encodeBinaryNat_injective ((List.eq_nil_of_length_eq_zero h0).trans
        encodeBinaryNat_zero.symm))
    rw [doubleBits, decide_eq_false hlen, ite_eq_right Bool.false_ne_true,
      encodeBinaryNat_eq_cons_of_ne_zero (2 * m) (by omega), show (2 * m) % 2 = 0 by omega,
      show (2 * m) / 2 = m by omega]; rfl

private lemma computableInPolyTime_doubleBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) doubleBits :=
  ComputableInPolyTime.ite
    ((ple (computableInPolyTime_length (id : List Bool → List Bool)) (pconst 0)).of_eq fun bs ↦ by
      dsimp only [Function.comp_apply, id_eq]; by_cases h : bs.length = 0 <;> simp [h])
    (pconst [])
    (((pconst false).prodMk (computableInPolyTime_id (id : List Bool → List Bool))).comp
      computableInPolyTime_list_cons)

private lemma computableInPolyTime_wrapBits :
    ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun bs : List Bool ↦ bs.flatMap (fun b ↦ [true, b]) ++ [false, false]) := by
  have hlen := computableInPolyTime_length (id : List Bool → List Bool)
  have hpair : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p : List Bool × ℕ ↦ [true, p.1.getD p.2 false]) :=
    ((pconst true).prodMk (((pgetD pfst psnd).prodMk (pconst [])).comp
      computableInPolyTime_list_cons)).comp computableInPolyTime_list_cons
  refine (((hlen.build_flatMap_bool hpair).prodMk (pconst [false, false])).comp
    computableInPolyTime_list_append).of_eq fun bs ↦ ?_
  dsimp only [Function.comp_apply, id_eq]; congr 1
  have hmap : bs = (List.range bs.length).map fun i ↦ bs.getD i false :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi)]
  conv_rhs => rw [hmap, List.flatMap_map]

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with | zero => simp | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma encodeBinaryNatList_append (a b : List ℕ) :
    encodeBinaryNatList (a ++ b) = encodeBinaryNatList a ++ encodeBinaryNatList b := by
  rw [encodeBinaryNatList_def, List.flatMap_append, ← encodeBinaryNatList_def,
    ← encodeBinaryNatList_def]

private lemma encodeBinaryNatList_ofFn :
    ∀ (m : ℕ) (f : Fin m → ℕ), encodeBinaryNatList (List.ofFn f) =
      (List.range m).flatMap fun i ↦ if h : i < m then encodeBinaryNatList [f ⟨i, h⟩] else []
  | 0, _ => by simp
  | m + 1, f => by
    have ih := encodeBinaryNatList_ofFn m (fun i : Fin m ↦ f i.succ)
    rw [List.ofFn_succ, encodeBinaryNatList_cons, ih]
    have hsplit : List.range (m + 1) = [0] ++ (List.range m).map (1 + ·) := by
      rw [Nat.add_comm m 1, list_range_add 1 m, List.range_one]
    rw [hsplit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_map]
    have h0 : 0 < m + 1 := Nat.succ_pos m
    simp only [h0, ↓reduceDIte, encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil,
      List.append_assoc]
    congr 1; congr 1; refine List.flatMap_congr fun i hi ↦ ?_
    have him := List.mem_range.mp hi; have his : i + 1 < m + 1 := by omega
    simp only [him, ↓reduceDIte, Fin.succ_mk, Nat.add_comm 1 i]; rw [dite_eq_left his]

/-- Polynomial-time many-one reduction mapping a Weighted Stable Set (Weighted Independent Set)
instance `I = (G, w, k)` to an equivalent `DPCPPricingInstance` with common denominator
`2 * (k - 1)` (`denomPred = 2 * k - 2`), `gammaNum v = 2 * w v`, `muNum = 0`, and empty pool
`[]` for `k ≥ 1`, and a yes-instance when `k = 0`. -/
def wisToDPCPPricing (I : WeightedIndependentSetInstance) : DPCPPricingInstance :=
  if I.target = 0 then yesWitnessDPCPPricing
  else
    { numVertices := I.numVertices, graph := I.graph, numP := I.numVertices, numQ := 1,
      pIdx := id, qIdx := fun _ ↦ ⟨0, Nat.zero_lt_one⟩, denomPred := 2 * I.target - 2,
      gammaNum := fun v ↦ 2 * I.weight v, muNum := fun _ ↦ 0, pool := [] }

/-- Exact soundness and completeness of `wisToDPCPPricing`: `I ∈ weightedIndependentSetLanguage`
if and only if `wisToDPCPPricing I ∈ dpcpPricingLanguage`. -/
theorem wisToDPCPPricing_mem_iff (I : WeightedIndependentSetInstance) :
    I ∈ weightedIndependentSetLanguage ↔ wisToDPCPPricing I ∈ dpcpPricingLanguage := by
  rcases eq_or_ne I.target 0 with hk0 | hk0
  · simp [wisToDPCPPricing, hk0, mem_weightedIndependentSetLanguage_of_target_eq_zero hk0,
      yesWitnessDPCPPricing_mem]
  · rw [mem_weightedIndependentSetLanguage_iff, dpcpPricingLanguage_def, Set.mem_ofPred_eq,
      wisToDPCPPricing, ite_eq_right hk0]
    dsimp only; refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
    have hmu : ∑ j ∈ S.image (fun _ : Fin I.numVertices ↦ (⟨0, Nat.zero_lt_one⟩ : Fin 1)), 0 = 0 :=
      Finset.sum_const_zero
    rw [and_iff_right List.not_mem_nil, hmu, add_zero, Finset.image_id, ← Finset.mul_sum]; omega

/-- `wisToDPCPPricing` is computable in polynomial time from `encodeWeightedIndependentSet` to
`encodeDPCPPricing`. -/
theorem computableInPolyTime_wisToDPCPPricing :
    ComputableInPolyTime encodeWeightedIndependentSet encodeDPCPPricing wisToDPCPPricing := by
  have hn := computableInPolyTime_numVertices_weightedIndependentSet
  have htargetBits : ComputableInPolyTime encodeWeightedIndependentSet (id : List Bool → List Bool)
      (fun I ↦ encodeBinaryNat I.target) :=
    computableInPolyTime_target_weightedIndependentSet.comp phbs
  have hisZero : ComputableInPolyTime encodeWeightedIndependentSet encodeBool
      (fun I ↦ decide (I.target = 0)) :=
    ((htargetBits.prodMk (pconst [])).comp computableInPolyTime_eqBits).of_eq fun I ↦ by
      dsimp only [Function.comp_apply]; rw [← encodeBinaryNat_zero, eqBits_encodeBinaryNat]
  have hnWrap := ((hn.comp computableInPolyTime_unary_to_encodeBinaryNat).comp phbs).comp
    computableInPolyTime_wrapBits
  have hdWrap := ((htargetBits.comp computableInPolyTime_decBits).comp
    computableInPolyTime_doubleBits).comp computableInPolyTime_wrapBits
  have hpIdxWrap : ComputableInPolyTime encodeWeightedIndependentSet (id : List Bool → List Bool)
      (fun I ↦ encodeBinaryNatList (List.ofFn fun v : Fin I.numVertices ↦ v.1)) := by
    refine (hn.build_flatMap_bool
      (((psnd.comp computableInPolyTime_unary_to_encodeBinaryNat).comp phbs).comp
        computableInPolyTime_wrapBits)).of_eq fun I ↦ ?_
    rw [encodeBinaryNatList_ofFn]; refine List.flatMap_congr fun i hi ↦ ?_
    simp [List.mem_range.mp hi, encodeBinaryNatList_cons, encodeBinaryNatList_nil]
  have hqIdxWrap : ComputableInPolyTime encodeWeightedIndependentSet (id : List Bool → List Bool)
      (fun I ↦ encodeBinaryNatList (List.ofFn fun _ : Fin I.numVertices ↦ 0)) := by
    refine (hn.build_flatMap_bool (pconst [false, false])).of_eq fun I ↦ ?_
    rw [encodeBinaryNatList_ofFn]; refine List.flatMap_congr fun i hi ↦ ?_
    simp [List.mem_range.mp hi, encodeBinaryNatList_cons, encodeBinaryNatList_nil]
  have hwDoubleWrap : ComputableInPolyTime encodeWeightedIndependentSet (id : List Bool → List Bool)
      (fun I ↦ encodeBinaryNatList (List.ofFn fun v : Fin I.numVertices ↦ 2 * I.weight v)) := by
    refine (hn.build_flatMap_bool
      (((computableInPolyTime_weightAt_weightedIndependentSet.comp phbs).comp
        computableInPolyTime_doubleBits).comp computableInPolyTime_wrapBits)).of_eq fun I ↦ ?_
    rw [encodeBinaryNatList_ofFn]; refine List.flatMap_congr fun i hi ↦ ?_
    have hi' := List.mem_range.mp hi; dsimp only [Function.comp_apply]
    rw [dite_eq_left hi', dite_eq_left hi', doubleBits_encodeBinaryNat, encodeBinaryNatList_cons,
      encodeBinaryNatList_nil, List.append_nil]
  let appendBits {f g : WeightedIndependentSetInstance → List Bool}
      (hf : ComputableInPolyTime encodeWeightedIndependentSet (id : List Bool → List Bool) f)
      (hg : ComputableInPolyTime encodeWeightedIndependentSet (id : List Bool → List Bool) g) :=
    (hf.prodMk hg).comp computableInPolyTime_list_append
  have h1 : encodeBinaryNat 1 = [true] := by
    rw [encodeBinaryNat_eq_cons_of_ne_zero 1 (by decide)]; simp
  have hnatMain : ComputableInPolyTime encodeWeightedIndependentSet encodeBinaryNatList
      (fun I ↦ ([I.numVertices, 1, 2 * I.target - 2, 0] ++
        List.ofFn (fun v : Fin I.numVertices ↦ v.1) ++ List.ofFn (fun _ : Fin I.numVertices ↦ 0) ++
        List.ofFn (fun v : Fin I.numVertices ↦ 2 * I.weight v) ++ [0])) := by
    refine (appendBits (appendBits (appendBits (appendBits
      (appendBits (appendBits (appendBits hnWrap (pconst [true, true, false, false]))
        hdWrap) (pconst [false, false])) hpIdxWrap) hqIdxWrap) hwDoubleWrap)
      (pconst [false, false])).of_encode_eq fun I ↦ ?_
    have hmul : 2 * (I.target - 1) = 2 * I.target - 2 := by omega
    simp only [Function.comp_apply, id_eq, decBits_encodeBinaryNat, doubleBits_encodeBinaryNat,
      hmul, encodeBinaryNatList_append]
    simp only [encodeBinaryNatList_cons, encodeBinaryNatList_nil, encodeBinaryNat_zero, h1,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, List.append_assoc,
      List.cons_append]
  have hcombined := ComputableInPolyTime.ite hisZero
    (pconst (yesWitnessDPCPPricing.toFinGraph, yesWitnessDPCPPricing.natList))
    (computableInPolyTime_toFinGraph_weightedIndependentSet.prodMk hnatMain)
  refine (hcombined.comp
    ((computableInPolyTime_id (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool))).reencode
      fun _ ↦ rfl)).of_encode_eq fun I ↦ ?_
  dsimp only [Function.comp_apply, id_eq]
  rcases eq_or_ne I.target 0 with hk0 | hk0
  · rw [wisToDPCPPricing, ite_eq_left hk0, decide_eq_true hk0, ite_eq_left rfl,
      encodeDPCPPricing_def]
  · rw [wisToDPCPPricing, ite_eq_right hk0, decide_eq_false hk0, ite_eq_right Bool.false_ne_true,
      encodeDPCPPricing_def, I.toFinGraph_def]
    congr 1; simp [DPCPPricingInstance.toFinGraph, DPCPPricingInstance.natList, List.ofFn_succ]

/-- Polynomial-time many-one reduction from `weightedIndependentSetLanguage` to
`dpcpPricingLanguage`. -/
theorem polyTimeManyOneReducible_wis_dpcpPricing :
    PolyTimeManyOneReducible encodeWeightedIndependentSet encodeDPCPPricing
      weightedIndependentSetLanguage dpcpPricingLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨wisToDPCPPricing, computableInPolyTime_wisToDPCPPricing, wisToDPCPPricing_mem_iff⟩

/-- Polynomial-time many-one reduction from canonical 3-SAT (`threeSATLanguage`) to
`dpcpPricingLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_dpcpPricing :
    PolyTimeManyOneReducible encodeThreeSAT encodeDPCPPricing
      threeSATLanguage dpcpPricingLanguage :=
  polyTimeManyOneReducible_threeSAT_weightedIndependentSet.trans
    polyTimeManyOneReducible_wis_dpcpPricing

/-- The DPCP pricing decision problem is unconditionally NP-hard under `encodeDPCPPricing`. -/
theorem dpcpPricingLanguage_isNPHard : IsNPHard encodeDPCPPricing dpcpPricingLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_dpcpPricing

/-- The DPCP pricing decision problem is unconditionally NP-complete under `encodeDPCPPricing`. -/
theorem dpcpPricingLanguage_isNPComplete : IsNPComplete encodeDPCPPricing dpcpPricingLanguage :=
  IsNPComplete.of_threeSAT_reducible dpcpPricingLanguage_inNP
    polyTimeManyOneReducible_threeSAT_dpcpPricing

/-- P = NP collapse characterization for `dpcpPricingLanguage`. -/
theorem inP_dpcpPricingLanguage_iff_eq :
    InP encodeDPCPPricing dpcpPricingLanguage ↔
      {S : Set DPCPPricingInstance | InP encodeDPCPPricing S} =
        {S : Set DPCPPricingInstance | InNP encodeDPCPPricing S} :=
  dpcpPricingLanguage_isNPComplete.inP_iff_eq

end Papers.arxiv_2610_09154
