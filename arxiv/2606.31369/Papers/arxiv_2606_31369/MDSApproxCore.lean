module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maël Dumas, "Constant-factor approximation
   of maximum distance-2 independent set in graphs of bounded merge-width", arXiv:2606.31369,
   https://arxiv.org/abs/2606.31369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Languages.Probabilistic.BitString
public import Papers.arxiv_2606_31369.GargKonemann
public import Papers.arxiv_2606_31369.SetCoverGap

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Probabilistic.Sampling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict Probabilistic Polynomial-Time Core for Minimum Dominating Set

Defines the strict probabilistic polynomial-time (`Cslib.Probability.IsPPTOn`) approximation
algorithm `mdsApproxAlg : Cslib.Complexity.Graph → Cslib.ProbComp (List ℕ)` for Minimum
Dominating Set (**Theorem 2.6**, `thm:approx_mds`, `main.tex:397-400`), combining the
polynomial-time dual Garg–Könemann multiplicities (`GargKonemann.lean`) with executable
multi-round randomized halving swept across all round counts `L ≤ Nat.size t₀`
(`SetCoverGap.lean`).

## Main definitions
- `halvingNum`, `halvingDen`: exact integer numerators and denominators of `halvingThresh`.
- `gkDualCopies`, `mdsMaxRounds`, `mdsRandLen`: polynomial-size explicit dual vertex copies and
  random tape length `O(n^4 log n)`.
- `mdsSurviving`, `mdsRoundPatch`, `mdsCandIdx`, `mdsApproxIdx`, `mdsApproxDet`, `mdsApproxAlg`:
  executable randomized halving algorithm and its seeded deterministic core.

## Main results
- `isPPTOn_mdsApproxAlg`: `mdsApproxAlg` is a strict probabilistic polynomial-time algorithm on
  encoded graphs `encGraph`.
- `mdsApproxIdx_spec`: deterministic structural invariants (no duplicates, bounded length,
  dominating property, and minimality over all candidate round counts `L ≤ mdsMaxRounds G`).
-/

public section

namespace Papers.arxiv_2606_31369

open SimpleGraph Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

section MDSCore

/-! ### 1. Exact Rational Halving Thresholds and Polynomial-Size Dual Copies -/

/-- Exact integer numerator of `halvingThresh L t₀ i / t₀`. -/
def halvingNum (L i : ℕ) : ℕ :=
  (List.range i).foldl (fun acc s ↦ acc * (8 * 4 ^ (L - 1 - s) - 3 ^ (L - 1 - s))) 1

/-- Exact integer denominator of `halvingThresh L t₀ i / t₀`. -/
def halvingDen (L i : ℕ) : ℕ :=
  (List.range i).foldl (fun acc s ↦ acc * (16 * 4 ^ (L - 1 - s))) 1

/-- Unary bounded power of `2`: computes `2 ^ min e (gkK G)` in polynomial unary size. -/
def unaryTwoPowBounded (G : Cslib.Complexity.Graph) (e : ℕ) : ℕ :=
  (fun a ↦ a + a)^[min e (gkK G)] 1

/-- Explicit list of `gkDualSum G = O(n^4)` vertex copies matching the Garg–Könemann dual
multiplicities `2 ^ bestE[u]`. -/
def gkDualCopies (G : Cslib.Complexity.Graph) : List ℕ :=
  (gkDualExps G).zipIdx.flatMap fun p ↦ List.replicate (unaryTwoPowBounded G p.1) p.2

/-- Maximum candidate halving rounds `Nat.size (gkDualThresh G)`. -/
def mdsMaxRounds (G : Cslib.Complexity.Graph) : ℕ :=
  (gkDualThresh G).size

/-- Unfolding equation for `mdsMaxRounds`. -/
theorem mdsMaxRounds_eq (G : Cslib.Complexity.Graph) :
    mdsMaxRounds G = (gkDualThresh G).size := by rfl

/-- Total number of uniform random coin flips sampled by `mdsApproxAlg G`. -/
@[expose] def mdsRandLen (G : Cslib.Complexity.Graph) : ℕ :=
  mdsMaxRounds G * (gkDualCopies G).length

/-- Product formula for the random tape length `mdsRandLen G`. -/
theorem mdsRandLen_eq_mul (G : Cslib.Complexity.Graph) :
    mdsRandLen G = mdsMaxRounds G * (gkDualCopies G).length := rfl

/-- Surviving copy indices after `i` rounds of coin flips stored in `bits`. -/
@[expose] def mdsSurviving (N₀ : ℕ) (bits : List Bool) (i : ℕ) : List ℕ :=
  (List.range N₀).filter fun p ↦ (List.range i).all fun j ↦ bits.getD (j * N₀ + p) false

/-- Membership characterization of `mdsSurviving`. -/
theorem mem_mdsSurviving {N₀ : ℕ} {bits : List Bool} {i p : ℕ} :
    p ∈ mdsSurviving N₀ bits i ↔ p < N₀ ∧ ∀ j < i, bits.getD (j * N₀ + p) false = true := by
  simp [mdsSurviving]

/-- `mdsSurviving N₀ bits i` has no duplicate indices. -/
theorem nodup_mdsSurviving (N₀ : ℕ) (bits : List Bool) (i : ℕ) :
    (mdsSurviving N₀ bits i).Nodup :=
  List.Nodup.filter _ List.nodup_range

/-- Context bundle for round-patch computation: `((((G, vs), copies), (t₀, L)), bits)`. -/
abbrev MDSCtx := (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × (ℕ × ℕ)) × List Bool

/-- Canonical Turing-machine encoding of `MDSCtx`. -/
abbrev encMDSCtx : MDSCtx ↪ List Bool :=
  encPair
    (encPair (encPair (encPair encGraph (encList encNat)) (encList encUnary))
      (encPair encNat encUnary))
    encBits

/-- Vertex-index patch added at halving round `i` for one representative per bad active trace. -/
@[expose] def mdsRoundPatch (G : Cslib.Complexity.Graph) (vs copies : List ℕ) (t₀ L : ℕ)
    (bits : List Bool) (i : ℕ) : List ℕ :=
  let N₀ := copies.length
  let si := mdsSurviving N₀ bits i
  let sNext := mdsSurviving N₀ bits (i + 1)
  let numI := halvingNum L i
  let denI := halvingDen L i
  let numN := halvingNum L (i + 1)
  let denN := halvingDen L (i + 1)
  let badVs := (List.range vs.length).filter fun v ↦
    let degI := si.countP fun p ↦ closedAdjBool G vs (copies.getD p 0) v
    let degN := sNext.countP fun p ↦ closedAdjBool G vs (copies.getD p 0) v
    decide (t₀ * numI ≤ degI * denI) &&
      decide (degN * denN < t₀ * numN) &&
      !(List.range v).any fun v' ↦
        si.all fun p ↦
          closedAdjBool G vs (copies.getD p 0) v == closedAdjBool G vs (copies.getD p 0) v'
  badVs.map fun v ↦
    copies.getD ((si.find? fun p ↦ closedAdjBool G vs (copies.getD p 0) v).getD 0) 0

/-- Candidate dominating set (as vertex indices) for a given round count `L`. -/
@[expose] def mdsCandIdx (G : Cslib.Complexity.Graph) (vs copies : List ℕ) (t₀ : ℕ)
    (bits : List Bool) (L : ℕ) : List ℕ :=
  let raw := (mdsSurviving copies.length bits L).map (fun p ↦ copies.getD p 0) ++
    (List.range L).flatMap (mdsRoundPatch G vs copies t₀ L bits)
  let dedup := (List.range vs.length).filter fun u ↦ raw.any fun a ↦ a == u
  if (List.range vs.length).all fun x ↦ dedup.any fun y ↦ closedAdjBool G vs x y then dedup
  else List.range vs.length

/-- Smallest valid dominating set (as vertex indices) across all candidate round counts
`L ≤ mdsMaxRounds G`. -/
def mdsApproxIdx (G : Cslib.Complexity.Graph) (bits : List Bool) : List ℕ :=
  let vs := G.distinctVertices
  let copies := gkDualCopies G
  let t₀ := gkDualThresh G
  let Lmax := mdsMaxRounds G
  (List.range (Lmax + 1)).foldl
    (fun best L ↦
      let cand := mdsCandIdx G vs copies t₀ bits L
      if cand.length < best.length then cand else best)
    (List.range vs.length)

/-- Seeded deterministic core of the randomized MDS approximation algorithm. -/
def mdsApproxDet (G : Cslib.Complexity.Graph) (bits : List Bool) : List ℕ :=
  (mdsApproxIdx G bits).map fun u ↦ G.distinctVertices.getD u 0

/-- Unfolding equation for `mdsApproxDet`. -/
theorem mdsApproxDet_eq (G : Cslib.Complexity.Graph) (bits : List Bool) :
    mdsApproxDet G bits = (mdsApproxIdx G bits).map fun u ↦ G.distinctVertices.getD u 0 := by rfl

/-- **Strict probabilistic polynomial-time approximation algorithm for Minimum Dominating Set**
(Theorem 2.6, `thm:approx_mds`, `main.tex:397-400`): samples `mdsRandLen G = O(n^4 log n)` fair
coins and runs multi-round randomized halving on the Garg–Könemann dual multiplicities. -/
@[expose] noncomputable def mdsApproxAlg (G : Cslib.Complexity.Graph) : Cslib.ProbComp (List ℕ) :=
  mdsApproxDet G <$> Cslib.BitString.sampleList (mdsRandLen G)

/-- Evaluation distribution of `mdsApproxAlg G` as a mapped uniform bitstring distribution. -/
theorem eval_mdsApproxAlg (G : Cslib.Complexity.Graph) :
    Cslib.ProbComp.eval (mdsApproxAlg G) =
      (Cslib.BitString.uniformList (mdsRandLen G)).map (mdsApproxDet G) := by
  simp [mdsApproxAlg, Cslib.BitString.eval_sampleList]

/-- Length of `mdsRoundPatch` equals the number of first-occurrence bad active vertices. -/
theorem length_mdsRoundPatch (G : Cslib.Complexity.Graph) (vs copies : List ℕ) (t₀ L : ℕ)
    (bits : List Bool) (i : ℕ) :
    (mdsRoundPatch G vs copies t₀ L bits i).length =
      ((List.range vs.length).filter fun v ↦
        let si := mdsSurviving copies.length bits i
        let sNext := mdsSurviving copies.length bits (i + 1)
        let degI := si.countP fun p ↦ closedAdjBool G vs (copies.getD p 0) v
        let degN := sNext.countP fun p ↦ closedAdjBool G vs (copies.getD p 0) v
        decide (t₀ * halvingNum L i ≤ degI * halvingDen L i) &&
          decide (degN * halvingDen L (i + 1) < t₀ * halvingNum L (i + 1)) &&
          !(List.range v).any fun v' ↦
            si.all fun p ↦
              closedAdjBool G vs (copies.getD p 0) v ==
                closedAdjBool G vs (copies.getD p 0) v').length := by
  simp [mdsRoundPatch]

/-- Membership criterion for `mdsRoundPatch`: any first-occurrence bad active vertex `v₀` whose
first surviving incident copy is `p` contributes `copies.getD p 0` to `mdsRoundPatch`. -/
theorem mem_mdsRoundPatch_of_find (G : Cslib.Complexity.Graph) (vs copies : List ℕ) (t₀ L : ℕ)
    (bits : List Bool) (i v₀ p : ℕ)
    (hv₀ : v₀ < vs.length)
    (hdegI : t₀ * halvingNum L i ≤
      ((mdsSurviving copies.length bits i).countP fun q ↦
        closedAdjBool G vs (copies.getD q 0) v₀) * halvingDen L i)
    (hdegN :
      ((mdsSurviving copies.length bits (i + 1)).countP fun q ↦
        closedAdjBool G vs (copies.getD q 0) v₀) * halvingDen L (i + 1) <
      t₀ * halvingNum L (i + 1))
    (hfirst : ∀ v' < v₀,
      ((mdsSurviving copies.length bits i).all fun q ↦
        closedAdjBool G vs (copies.getD q 0) v₀ ==
          closedAdjBool G vs (copies.getD q 0) v') = false)
    (hfind : ((mdsSurviving copies.length bits i).find? fun q ↦
      closedAdjBool G vs (copies.getD q 0) v₀) = some p) :
    copies.getD p 0 ∈ mdsRoundPatch G vs copies t₀ L bits i := by
  dsimp only [mdsRoundPatch]
  refine List.mem_map.mpr ⟨v₀, ?_, by rw [hfind]; rfl⟩
  refine List.mem_filter.mpr ⟨List.mem_range.mpr hv₀, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false]
  refine ⟨⟨hdegI, hdegN⟩, fun v' hv' ↦ ?_⟩
  rw [hfirst v' (List.mem_range.mp hv')]
  exact Bool.noConfusion

/-- When the deduplicated candidate list inside `mdsCandIdx` dominates all vertices, `mdsCandIdx`
returns that deduplicated list without falling back to `List.range vs.length`. -/
theorem mdsCandIdx_eq_dedup_of_dom (G : Cslib.Complexity.Graph) (vs copies : List ℕ) (t₀ : ℕ)
    (bits : List Bool) (L : ℕ)
    (hdom :
      let raw := (mdsSurviving copies.length bits L).map (fun p ↦ copies.getD p 0) ++
        (List.range L).flatMap (mdsRoundPatch G vs copies t₀ L bits)
      let dedup := (List.range vs.length).filter fun u ↦ raw.any fun a ↦ a == u
      ((List.range vs.length).all fun x ↦ dedup.any fun y ↦ closedAdjBool G vs x y) = true) :
    mdsCandIdx G vs copies t₀ bits L =
      (List.range vs.length).filter fun u ↦
        ((mdsSurviving copies.length bits L).map (fun p ↦ copies.getD p 0) ++
          (List.range L).flatMap (mdsRoundPatch G vs copies t₀ L bits)).any fun a ↦ a == u := by
  dsimp only [mdsCandIdx]
  simp only [hdom, ↓reduceIte]

/-! ### 2. Exact Arithmetic Identities for `halvingNum`, `halvingDen`, and `gkDualCopies` -/

private theorem three_pow_le_eight_mul_four_pow (r : ℕ) : 3 ^ r ≤ 8 * 4 ^ r := by
  have h1 : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
  omega

/-- Positivity of `halvingNum L i`. -/
theorem halvingNum_pos (L i : ℕ) : 0 < halvingNum L i := by
  unfold halvingNum
  induction i with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have h1 : 3 ^ (L - 1 - k) ≤ 4 ^ (L - 1 - k) := Nat.pow_le_pow_left (by norm_num) _
    have h2 : 0 < 4 ^ (L - 1 - k) := by positivity
    exact Nat.mul_pos ih (by omega)

/-- Positivity of `halvingDen L i`. -/
theorem halvingDen_pos (L i : ℕ) : 0 < halvingDen L i := by
  unfold halvingDen
  induction i with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact Nat.mul_pos ih (by positivity)

private theorem halvingNum_div_halvingDen (L i : ℕ) :
    (halvingNum L i : ℝ) / (halvingDen L i : ℝ) = halvingProd L i / (2 : ℝ) ^ i := by
  unfold halvingNum halvingDen
  induction i with
  | zero => simp [halvingProd_zero]
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, halvingProd_succ]
    set r := L - 1 - k
    have hsub : ((8 * 4 ^ r - 3 ^ r : ℕ) : ℝ) = 8 * (4 : ℝ) ^ r - (3 : ℝ) ^ r := by
      rw [Nat.cast_sub (three_pow_le_eight_mul_four_pow r)]
      push_cast; ring
    have hden_pos : (0 : ℝ) < (halvingDen L k : ℝ) := by exact_mod_cast halvingDen_pos L k
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ r := by positivity
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [Nat.cast_mul, Nat.cast_mul, hsub, mul_div_mul_comm, ih]
    push_cast
    rw [div_pow, pow_succ]
    field_simp
    ring

/-- Exact rational expression for `halvingThresh L t₀ i`. -/
theorem halvingThresh_eq_div (L t₀ i : ℕ) :
    halvingThresh L t₀ i = (t₀ : ℝ) * (halvingNum L i : ℝ) / (halvingDen L i : ℝ) := by
  rw [halvingThresh_eq_mul_div, ← halvingNum_div_halvingDen]
  ring

/-- Integer comparison equivalence for `halvingThresh L t₀ i ≤ k`. -/
theorem halvingThresh_le_iff (L t₀ i k : ℕ) :
    halvingThresh L t₀ i ≤ (k : ℝ) ↔ t₀ * halvingNum L i ≤ k * halvingDen L i := by
  rw [halvingThresh_eq_div, div_le_iff₀ (by exact_mod_cast halvingDen_pos L i)]
  exact_mod_cast Iff.rfl

/-- Integer comparison equivalence for `k < halvingThresh L t₀ i`. -/
theorem lt_halvingThresh_iff (L t₀ i k : ℕ) :
    (k : ℝ) < halvingThresh L t₀ i ↔ k * halvingDen L i < t₀ * halvingNum L i := by
  rw [halvingThresh_eq_div, lt_div_iff₀ (by exact_mod_cast halvingDen_pos L i)]
  exact_mod_cast Iff.rfl

private theorem unaryTwoPowBounded_eq_two_pow (G : Cslib.Complexity.Graph) (e : ℕ) :
    unaryTwoPowBounded G e = 2 ^ min e (gkK G) := by
  unfold unaryTwoPowBounded
  have haux : ∀ m : ℕ, (fun a : ℕ ↦ a + a)^[m] 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ, mul_two]
  exact haux (min e (gkK G))

/-- The explicit copy list `gkDualCopies G` has total length `gkDualSum G`. -/
theorem length_gkDualCopies (G : Cslib.Complexity.Graph) :
    (gkDualCopies G).length = gkDualSum G := by
  rw [← sum_gkDualMult_eq G]
  have haux : ∀ (l : List ℕ) (k : ℕ), (∀ a ∈ l, a ≤ gkK G) →
      ((l.zipIdx k).flatMap fun p ↦ List.replicate (unaryTwoPowBounded G p.1) p.2).length =
        gkWeightSum l := by
    intro l
    induction l with
    | nil => intro k _; simp [gkWeightSum_nil]
    | cons a t ih =>
      intro k hl
      simp only [List.zipIdx_cons, List.flatMap_cons, List.length_append, List.length_replicate,
        gkWeightSum_cons]
      have ha : a ≤ gkK G := hl a (List.mem_cons_self ..)
      rw [unaryTwoPowBounded_eq_two_pow, Nat.min_eq_left ha]
      have hih := ih (k + 1) fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
      omega
  exact (haux (gkDualExps G) 0 (gkDualExps_le_gkK G)).trans (gkWeightSum_gkDualExps_eq G)

/-- Every entry in `gkDualCopies G` is a valid vertex index `< G.distinctVertices.length`. -/
theorem gkDualCopies_lt (G : Cslib.Complexity.Graph) :
    ∀ u ∈ gkDualCopies G, u < G.distinctVertices.length := by
  have haux : ∀ (l : List ℕ) (k : ℕ) (u : ℕ),
      u ∈ ((l.zipIdx k).flatMap fun p ↦ List.replicate (unaryTwoPowBounded G p.1) p.2) →
        k ≤ u ∧ u < k + l.length := by
    intro l
    induction l with
    | nil => intro k u hu; simp at hu
    | cons a t ih =>
      intro k u hu
      simp only [List.zipIdx_cons, List.flatMap_cons, List.mem_append, List.mem_replicate] at hu
      rcases hu with ⟨_, rfl⟩ | hu'
      · simp
      · obtain ⟨h1, h2⟩ := ih (k + 1) u hu'
        simp; omega
  intro u hu
  have h := (haux (gkDualExps G) 0 u hu).2
  rw [Nat.zero_add, length_gkDualExps] at h
  exact h

/-- Multiplicity of vertex index `u` in `gkDualCopies G` equals `2 ^ (gkDualExps G).getD u 0`. -/
theorem count_gkDualCopies (G : Cslib.Complexity.Graph) {u : ℕ}
    (hu : u < G.distinctVertices.length) :
    (gkDualCopies G).count u = 2 ^ ((gkDualExps G).getD u 0) := by
  have haux : ∀ (l : List ℕ) (k : ℕ) (u : ℕ), (∀ a ∈ l, a ≤ gkK G) →
      (((l.zipIdx k).flatMap fun p ↦ List.replicate (unaryTwoPowBounded G p.1) p.2).count u) =
        if k ≤ u ∧ u < k + l.length then 2 ^ (l.getD (u - k) 0) else 0 := by
    intro l
    induction l with
    | nil => intro k u _; simp
    | cons a t ih =>
      intro k u hl
      simp only [List.zipIdx_cons, List.flatMap_cons, List.count_append, List.count_replicate,
        List.length_cons]
      have ha : a ≤ gkK G := hl a (List.mem_cons_self ..)
      rw [unaryTwoPowBounded_eq_two_pow, Nat.min_eq_left ha,
        ih (k + 1) u (fun b hb ↦ hl b (List.mem_cons_of_mem _ hb))]
      by_cases huk : u = k
      · subst huk
        have h2 : u ≤ u ∧ u < u + (t.length + 1) := by omega
        simp [h2]
      · have hbeq : (k == u) = false := beq_false_of_ne (Ne.symm huk)
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        by_cases hrange : k + 1 ≤ u ∧ u < k + 1 + t.length
        · have hrange' : k ≤ u ∧ u < k + (t.length + 1) := by omega
          simp only [hrange, hrange']
          have hsub : u - k = (u - (k + 1)) + 1 := by omega
          rw [hsub, List.getD_cons_succ]
        · have hrange' : ¬ (k ≤ u ∧ u < k + (t.length + 1)) := by omega
          simp only [hrange, hrange', ↓reduceIte]
  have h1 := haux (gkDualExps G) 0 u (gkDualExps_le_gkK G)
  rw [Nat.zero_add, length_gkDualExps, Nat.sub_zero] at h1
  have hcond : 0 ≤ u ∧ u < G.distinctVertices.length := ⟨Nat.zero_le _, hu⟩
  simp only [hcond] at h1
  exact h1

/-! ### 3. Polynomial-Time and Strict PPT Certificates -/

private theorem log2_two_pow_le (m : ℕ) : Nat.log2 (2 ^ m) ≤ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.log2_eq_log_two] at ih ⊢
    rw [Nat.log_pow (by norm_num)]

private theorem computableInPolyTime_halvingNum :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ halvingNum p.1 p.2)
      (encPair encUnary encUnary) encNat := by
  unfold halvingNum
  let encP := encPair encUnary encUnary
  have hpar := ComputableInPolyTime.fst encUnary encUnary
  have hlist : ComputableInPolyTime (fun p : ℕ × ℕ ↦ List.range p.2) encP (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encUnary encUnary)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 * (8 * 4 ^ (q.1.1 - 1 - q.2) - 3 ^ (q.1.1 - 1 - q.2)))
      (encPair (encPair encUnary encNat) encUnary) encNat := by
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encNat) encUnary
    have hq2 := ComputableInPolyTime.snd (encPair encUnary encNat) encUnary
    have hL := hq1.fst'
    have hacc := hq1.snd'
    have hexp := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hL (ComputableInPolyTime.const 1)) hq2
    have h4 := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 4) hexp
    have h3 := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 3) hexp
    have h84 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 8) h4
    have hdiff := ComputableInPolyTime.binary_sub' h84 h3
    exact ComputableInPolyTime.binary_mul' hacc hdiff
  refine (ComputableInPolyTime.foldlWith_spec
    (encIn := encP) (encP := encUnary) (encA := encUnary) (encL := encList encUnary)
    (encB := encNat)
    (par := Prod.fst) (list := fun p : ℕ × ℕ ↦ List.range p.2) (init := fun _ ↦ 1)
    (step := fun L acc s ↦ acc * (8 * 4 ^ (L - 1 - s) - 3 ^ (L - 1 - s)))
    hpar hlist (ComputableInPolyTime.const 1) hstep
    (fun p consumed acc ↦ acc ≤ 2 ^ (consumed.length * (2 * p.1 + 4)))
    (fun _ ↦ by simp)
    (fun p consumed acc s _ hinv ↦ by
      simp only [List.length_append, List.length_singleton]
      have hfac : 8 * 4 ^ (p.1 - 1 - s) - 3 ^ (p.1 - 1 - s) ≤ 2 ^ (2 * p.1 + 4) := by
        calc 8 * 4 ^ (p.1 - 1 - s) - 3 ^ (p.1 - 1 - s)
            ≤ 8 * 4 ^ (p.1 - 1 - s) := Nat.sub_le _ _
          _ ≤ 8 * 4 ^ p.1 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ ≤ 16 * 4 ^ p.1 := by omega
          _ = 2 ^ (2 * p.1 + 4) := by
              rw [pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
      calc acc * (8 * 4 ^ (p.1 - 1 - s) - 3 ^ (p.1 - 1 - s))
          ≤ 2 ^ (consumed.length * (2 * p.1 + 4)) * 2 ^ (2 * p.1 + 4) := Nat.mul_le_mul hinv hfac
        _ = 2 ^ ((consumed.length + 1) * (2 * p.1 + 4)) := by
            rw [← pow_add, Nat.add_mul, Nat.one_mul])
    (size := fun p ↦ 4 * ((encP p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 4 2 fun _ ↦ le_rfl)
    (fun p consumed acc hpref hinv ↦ by
      have hlen_c : consumed.length ≤ p.2 := by simpa using hpref.length_le
      have h1 : (encNat acc).length ≤ consumed.length * (2 * p.1 + 4) + 1 := by
        have hlog := length_encNat_le_log2 hinv
        have h2 := log2_two_pow_le (consumed.length * (2 * p.1 + 4))
        omega
      have hp1 : p.1 ≤ (encP p).length := by
        have h := length_le_encPair_left encUnary encUnary p
        rw [encUnary_apply, List.length_replicate] at h
        exact h
      have hp2 : p.2 ≤ (encP p).length := by
        have h := length_le_encPair_right encUnary encUnary p
        rw [encUnary_apply, List.length_replicate] at h
        exact h
      nlinarith)).1

private theorem computableInPolyTime_halvingDen :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ halvingDen p.1 p.2)
      (encPair encUnary encUnary) encNat := by
  unfold halvingDen
  let encP := encPair encUnary encUnary
  have hpar := ComputableInPolyTime.fst encUnary encUnary
  have hlist : ComputableInPolyTime (fun p : ℕ × ℕ ↦ List.range p.2) encP (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encUnary encUnary)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 * (16 * 4 ^ (q.1.1 - 1 - q.2)))
      (encPair (encPair encUnary encNat) encUnary) encNat := by
    have hq1 := ComputableInPolyTime.fst (encPair encUnary encNat) encUnary
    have hq2 := ComputableInPolyTime.snd (encPair encUnary encNat) encUnary
    have hexp := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_sub' hq1.fst' (ComputableInPolyTime.const 1)) hq2
    have h4 := ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const 4) hexp
    have h16 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 16) h4
    exact ComputableInPolyTime.binary_mul' hq1.snd' h16
  refine (ComputableInPolyTime.foldlWith_spec
    (encIn := encP) (encP := encUnary) (encA := encUnary) (encL := encList encUnary)
    (encB := encNat)
    (par := Prod.fst) (list := fun p : ℕ × ℕ ↦ List.range p.2) (init := fun _ ↦ 1)
    (step := fun L acc s ↦ acc * (16 * 4 ^ (L - 1 - s)))
    hpar hlist (ComputableInPolyTime.const 1) hstep
    (fun p consumed acc ↦ acc ≤ 2 ^ (consumed.length * (2 * p.1 + 4)))
    (fun _ ↦ by simp)
    (fun p consumed acc s _ hinv ↦ by
      simp only [List.length_append, List.length_singleton]
      have hfac : 16 * 4 ^ (p.1 - 1 - s) ≤ 2 ^ (2 * p.1 + 4) := by
        calc 16 * 4 ^ (p.1 - 1 - s)
            ≤ 16 * 4 ^ p.1 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by norm_num) (by omega))
          _ = 2 ^ (2 * p.1 + 4) := by
              rw [pow_add, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
      calc acc * (16 * 4 ^ (p.1 - 1 - s))
          ≤ 2 ^ (consumed.length * (2 * p.1 + 4)) * 2 ^ (2 * p.1 + 4) := Nat.mul_le_mul hinv hfac
        _ = 2 ^ ((consumed.length + 1) * (2 * p.1 + 4)) := by
            rw [← pow_add, Nat.add_mul, Nat.one_mul])
    (size := fun p ↦ 4 * ((encP p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 4 2 fun _ ↦ le_rfl)
    (fun p consumed acc hpref hinv ↦ by
      have hlen_c : consumed.length ≤ p.2 := by simpa using hpref.length_le
      have h1 : (encNat acc).length ≤ consumed.length * (2 * p.1 + 4) + 1 := by
        have hlog := length_encNat_le_log2 hinv
        have h2 := log2_two_pow_le (consumed.length * (2 * p.1 + 4))
        omega
      have hp1 : p.1 ≤ (encP p).length := by
        have h := length_le_encPair_left encUnary encUnary p
        rw [encUnary_apply, List.length_replicate] at h
        exact h
      have hp2 : p.2 ≤ (encP p).length := by
        have h := length_le_encPair_right encUnary encUnary p
        rw [encUnary_apply, List.length_replicate] at h
        exact h
      nlinarith)).1

private theorem computableInPolyTime_unaryTwoPowBounded :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ ↦ unaryTwoPowBounded p.1 p.2)
      (encPair encGraph encUnary) encUnary := by
  unfold unaryTwoPowBounded
  let encIn := encPair encGraph encUnary
  have hK := computableInPolyTime_gkK.comp (ComputableInPolyTime.fst encGraph encUnary)
  have hcount : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ ↦ min p.2 (gkK p.1))
      encIn encUnary :=
    ComputableInPolyTime.unary_min.comp ((ComputableInPolyTime.snd encGraph encUnary).prod hK)
  have hstep : ComputableInPolyTime (fun a : ℕ ↦ a + a) encUnary encUnary :=
    ComputableInPolyTime.unary_add' ComputableInPolyTime.id' ComputableInPolyTime.id'
  refine (ComputableInPolyTime.iterate_spec (encIn := encIn) (encState := encUnary)
    hcount (ComputableInPolyTime.const 1) hstep
    (fun _ i a ↦ a = 2 ^ i) (fun _ ↦ rfl)
    (fun _ i a _ ha ↦ by rw [ha, pow_succ, mul_two])
    (size := fun p ↦ 216 * ((encIn p).length + 1) ^ 3)
    (PolyBounded.of_forall_le 216 3 fun _ ↦ le_rfl)
    (fun p i a hi ha ↦ by
      simp only [encUnary_apply, List.length_replicate, ha]
      have hiK : i ≤ gkK p.1 := hi.trans (Nat.min_le_right _ _)
      have hpowK : 2 ^ gkK p.1 ≤ 8 * (p.1.distinctVertices.length + 2) ^ 3 := two_pow_gkK_le p.1
      have hnL : p.1.distinctVertices.length ≤ (encIn p).length :=
        p.1.length_distinctVertices_le.trans (length_le_encPair_left encGraph encUnary p)
      have h3 : p.1.distinctVertices.length + 2 ≤ 3 * ((encIn p).length + 1) := by omega
      calc 2 ^ i ≤ 2 ^ gkK p.1 := Nat.pow_le_pow_right (by norm_num) hiK
        _ ≤ 8 * (p.1.distinctVertices.length + 2) ^ 3 := hpowK
        _ ≤ 8 * (3 * ((encIn p).length + 1)) ^ 3 :=
            Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h3 3)
        _ = 216 * ((encIn p).length + 1) ^ 3 := by ring)).1

private theorem computableInPolyTime_gkDualCopies :
    ComputableInPolyTime gkDualCopies encGraph (encList encUnary) := by
  unfold gkDualCopies
  have hzip := (ComputableInPolyTime.zipIdx encUnary).comp computableInPolyTime_gkDualExps
  have h1 := ComputableInPolyTime.fst encGraph (encPair encUnary encUnary)
  have h2 := ComputableInPolyTime.snd encGraph (encPair encUnary encUnary)
  have hcnt := computableInPolyTime_unaryTwoPowBounded.comp (h1.prod h2.fst')
  exact ComputableInPolyTime.flatMapWithInput hzip
    (ComputableInPolyTime.replicate hcnt h2.snd')

private theorem computableInPolyTime_mdsMaxRounds :
    ComputableInPolyTime mdsMaxRounds encGraph encUnary :=
  ComputableInPolyTime.binary_size.comp computableInPolyTime_gkDualThresh

private theorem computableInPolyTime_mdsRandLen :
    ComputableInPolyTime mdsRandLen encGraph encUnary :=
  ComputableInPolyTime.unary_mul' computableInPolyTime_mdsMaxRounds
    ((ComputableInPolyTime.length_list encUnary).comp computableInPolyTime_gkDualCopies)

private theorem computableInPolyTime_mdsSurviving :
    ComputableInPolyTime
      (fun q : (ℕ × List Bool) × ℕ ↦ mdsSurviving q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encBits) encUnary) (encList encUnary) := by
  unfold mdsSurviving
  let encIn := encPair (encPair encUnary encBits) encUnary
  have hq1 := ComputableInPolyTime.fst (encPair encUnary encBits) encUnary
  have hq2 := ComputableInPolyTime.snd (encPair encUnary encBits) encUnary
  have hlist := ComputableInPolyTime.range.comp hq1.fst'
  refine ComputableInPolyTime.filterWithInput hlist ?_
  have hr1 := ComputableInPolyTime.fst encIn encUnary
  have hr2 := ComputableInPolyTime.snd encIn encUnary
  have hjlist := ComputableInPolyTime.range.comp hr1.snd'
  refine ComputableInPolyTime.allWithInput hjlist ?_
  have hs1 := ComputableInPolyTime.fst (encPair encIn encUnary) encUnary
  have hs2 := ComputableInPolyTime.snd (encPair encIn encUnary) encUnary
  have hN0 := hs1.fst'.fst'.fst'
  have hbits := hs1.fst'.fst'.snd'
  have hp := hs1.snd'
  have hidx := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hs2 hN0) hp
  exact ComputableInPolyTime.bitsGetDWithInput hbits hidx false

private theorem computableInPolyTime_mdsRoundPatch :
    ComputableInPolyTime
      (fun q : MDSCtx × ℕ ↦
        mdsRoundPatch q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2.1 q.1.1.2.2 q.1.2 q.2)
      (encPair encMDSCtx encUnary) (encList encUnary) := by
  unfold mdsRoundPatch
  let encIn := encPair encMDSCtx encUnary
  have hctx := ComputableInPolyTime.fst encMDSCtx encUnary
  have hi := ComputableInPolyTime.snd encMDSCtx encUnary
  have hGvs := hctx.fst'.fst'.fst'
  have hvs := hGvs.snd'
  have hcopies := hctx.fst'.fst'.snd'
  have ht0 := hctx.fst'.snd'.fst'
  have hL := hctx.fst'.snd'.snd'
  have hbits := hctx.snd'
  have hN0 := (ComputableInPolyTime.length_list encUnary).comp hcopies
  have hi1 := ComputableInPolyTime.unary_add' hi (ComputableInPolyTime.const 1)
  have hsi := computableInPolyTime_mdsSurviving.comp ((hN0.prod hbits).prod hi)
  have hsNext := computableInPolyTime_mdsSurviving.comp ((hN0.prod hbits).prod hi1)
  have hnumI := computableInPolyTime_halvingNum.comp (hL.prod hi)
  have hdenI := computableInPolyTime_halvingDen.comp (hL.prod hi)
  have hnumN := computableInPolyTime_halvingNum.comp (hL.prod hi1)
  have hdenN := computableInPolyTime_halvingDen.comp (hL.prod hi1)
  have hvRange :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hvs)
  have hbadVs : ComputableInPolyTime
      (fun q : MDSCtx × ℕ ↦
        (List.range q.1.1.1.1.2.length).filter fun v ↦
          let si := mdsSurviving q.1.1.1.2.length q.1.2 q.2
          let sNext := mdsSurviving q.1.1.1.2.length q.1.2 (q.2 + 1)
          let degI := si.countP fun p ↦
            closedAdjBool q.1.1.1.1.1 q.1.1.1.1.2 (q.1.1.1.2.getD p 0) v
          let degN := sNext.countP fun p ↦
            closedAdjBool q.1.1.1.1.1 q.1.1.1.1.2 (q.1.1.1.2.getD p 0) v
          decide (q.1.1.2.1 * halvingNum q.1.1.2.2 q.2 ≤ degI * halvingDen q.1.1.2.2 q.2) &&
            decide (degN * halvingDen q.1.1.2.2 (q.2 + 1) <
              q.1.1.2.1 * halvingNum q.1.1.2.2 (q.2 + 1)) &&
            !(List.range v).any fun v' ↦
              si.all fun p ↦
                closedAdjBool q.1.1.1.1.1 q.1.1.1.1.2 (q.1.1.1.2.getD p 0) v ==
                  closedAdjBool q.1.1.1.1.1 q.1.1.1.1.2 (q.1.1.1.2.getD p 0) v')
      encIn (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hvRange ?_
    let encV := encPair encIn encUnary
    have hq := ComputableInPolyTime.fst encIn encUnary
    have hv := ComputableInPolyTime.snd encIn encUnary
    have hdegI : ComputableInPolyTime
        (fun r : (MDSCtx × ℕ) × ℕ ↦
          (mdsSurviving r.1.1.1.1.2.length r.1.1.2 r.1.2).countP fun p ↦
            closedAdjBool r.1.1.1.1.1.1 r.1.1.1.1.1.2 (r.1.1.1.1.2.getD p 0) r.2)
        encV encUnary := by
      refine ComputableInPolyTime.countPWithInput (hsi.comp hq) ?_
      have hr := ComputableInPolyTime.fst encV encUnary
      have hp := ComputableInPolyTime.snd encV encUnary
      have hcp := ComputableInPolyTime.listGetDWithInput (hcopies.comp (hq.comp hr)) hp 0
      exact computableInPolyTime_closedAdjBool.comp
        ((hGvs.comp (hq.comp hr)).prod (hcp.prod (hv.comp hr)))
    have hdegN : ComputableInPolyTime
        (fun r : (MDSCtx × ℕ) × ℕ ↦
          (mdsSurviving r.1.1.1.1.2.length r.1.1.2 (r.1.2 + 1)).countP fun p ↦
            closedAdjBool r.1.1.1.1.1.1 r.1.1.1.1.1.2 (r.1.1.1.1.2.getD p 0) r.2)
        encV encUnary := by
      refine ComputableInPolyTime.countPWithInput (hsNext.comp hq) ?_
      have hr := ComputableInPolyTime.fst encV encUnary
      have hp := ComputableInPolyTime.snd encV encUnary
      have hcp := ComputableInPolyTime.listGetDWithInput (hcopies.comp (hq.comp hr)) hp 0
      exact computableInPolyTime_closedAdjBool.comp
        ((hGvs.comp (hq.comp hr)).prod (hcp.prod (hv.comp hr)))
    have hdegIB := ComputableInPolyTime.unary_to_binary.comp hdegI
    have hdegNB := ComputableInPolyTime.unary_to_binary.comp hdegN
    have hc1 := ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.binary_mul' (ht0.comp hq) (hnumI.comp hq))
      (ComputableInPolyTime.binary_mul' hdegIB (hdenI.comp hq))
    have hc2 := ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.binary_mul' hdegNB (hdenN.comp hq))
      (ComputableInPolyTime.binary_mul' (ht0.comp hq) (hnumN.comp hq))
    have hdup : ComputableInPolyTime
        (fun r : (MDSCtx × ℕ) × ℕ ↦
          (List.range r.2).any fun v' ↦
            (mdsSurviving r.1.1.1.1.2.length r.1.1.2 r.1.2).all fun p ↦
              closedAdjBool r.1.1.1.1.1.1 r.1.1.1.1.1.2 (r.1.1.1.1.2.getD p 0) r.2 ==
                closedAdjBool r.1.1.1.1.1.1 r.1.1.1.1.1.2 (r.1.1.1.1.2.getD p 0) v')
        encV encBool := by
      refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hv) ?_
      let encVV := encPair encV encUnary
      have hr := ComputableInPolyTime.fst encV encUnary
      have hv' := ComputableInPolyTime.snd encV encUnary
      refine ComputableInPolyTime.allWithInput (hsi.comp (hq.comp hr)) ?_
      have hs := ComputableInPolyTime.fst encVV encUnary
      have hp := ComputableInPolyTime.snd encVV encUnary
      have hcp := ComputableInPolyTime.listGetDWithInput
        (hcopies.comp (hq.comp (hr.comp hs))) hp 0
      have ha1 := computableInPolyTime_closedAdjBool.comp
        ((hGvs.comp (hq.comp (hr.comp hs))).prod (hcp.prod (hv.comp (hr.comp hs))))
      have ha2 := computableInPolyTime_closedAdjBool.comp
        ((hGvs.comp (hq.comp (hr.comp hs))).prod (hcp.prod (hv'.comp hs)))
      exact ComputableInPolyTime.beq ha1 ha2
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2)
      (ComputableInPolyTime.bool_not.comp hdup)
  refine ComputableInPolyTime.mapWithInput hbadVs ?_
  let encV := encPair encIn encUnary
  have hq := ComputableInPolyTime.fst encIn encUnary
  have hv := ComputableInPolyTime.snd encIn encUnary
  have hfind : ComputableInPolyTime
      (fun r : (MDSCtx × ℕ) × ℕ ↦
        (mdsSurviving r.1.1.1.1.2.length r.1.1.2 r.1.2).find? fun p ↦
          closedAdjBool r.1.1.1.1.1.1 r.1.1.1.1.1.2 (r.1.1.1.1.2.getD p 0) r.2)
      encV (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput (hsi.comp hq) ?_
    have hr := ComputableInPolyTime.fst encV encUnary
    have hp := ComputableInPolyTime.snd encV encUnary
    have hcp := ComputableInPolyTime.listGetDWithInput (hcopies.comp (hq.comp hr)) hp 0
    exact computableInPolyTime_closedAdjBool.comp
      ((hGvs.comp (hq.comp hr)).prod (hcp.prod (hv.comp hr)))
  have hidx := ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.listGetDWithInput (hcopies.comp hq) hidx 0

private theorem computableInPolyTime_mdsCandIdx :
    ComputableInPolyTime
      (fun q : MDSCtx ↦ mdsCandIdx q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.2 q.1.2.2)
      encMDSCtx (encList encUnary) := by
  unfold mdsCandIdx
  let encBase := encPair (encPair (encPair encGraph (encList encNat)) (encList encUnary))
    (encPair encNat encUnary)
  have hbase := ComputableInPolyTime.fst encBase encBits
  have hGvs := hbase.fst'.fst'
  have hvs := hGvs.snd'
  have hcopies := hbase.fst'.snd'
  have hL := hbase.snd'.snd'
  have hbits := ComputableInPolyTime.snd encBase encBits
  have hN0 := (ComputableInPolyTime.length_list encUnary).comp hcopies
  have hsurv := computableInPolyTime_mdsSurviving.comp ((hN0.prod hbits).prod hL)
  have hsurvMap : ComputableInPolyTime
      (fun q : MDSCtx ↦ (mdsSurviving q.1.1.2.length q.2 q.1.2.2).map fun p ↦ q.1.1.2.getD p 0)
      encMDSCtx (encList encUnary) :=
    ComputableInPolyTime.mapWithInput hsurv
      (ComputableInPolyTime.listGetDWithInput
        (hcopies.comp (ComputableInPolyTime.fst encMDSCtx encUnary))
        (ComputableInPolyTime.snd encMDSCtx encUnary) 0)
  have hpatches : ComputableInPolyTime
      (fun q : MDSCtx ↦
        (List.range q.1.2.2).flatMap
          (mdsRoundPatch q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2))
      encMDSCtx (encList encUnary) :=
    ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hL)
      computableInPolyTime_mdsRoundPatch
  have hraw := (ComputableInPolyTime.listAppend encUnary).comp (hsurvMap.prod hpatches)
  have hvRange :=
    ComputableInPolyTime.range.comp ((ComputableInPolyTime.length_list encNat).comp hvs)
  have hdedup : ComputableInPolyTime
      (fun q : MDSCtx ↦
        (List.range q.1.1.1.2.length).filter fun u ↦
          ((mdsSurviving q.1.1.2.length q.2 q.1.2.2).map (fun p ↦ q.1.1.2.getD p 0) ++
            (List.range q.1.2.2).flatMap
              (mdsRoundPatch q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2)).any fun a ↦
                a == u)
      encMDSCtx (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hvRange ?_
    have hr1 := ComputableInPolyTime.fst encMDSCtx encUnary
    have hr2 := ComputableInPolyTime.snd encMDSCtx encUnary
    refine ComputableInPolyTime.anyWithInput (hraw.comp hr1) ?_
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.snd (encPair encMDSCtx encUnary) encUnary)
      (hr2.comp (ComputableInPolyTime.fst (encPair encMDSCtx encUnary) encUnary))
  have hdom : ComputableInPolyTime
      (fun q : MDSCtx ↦
        (List.range q.1.1.1.2.length).all fun x ↦
          ((List.range q.1.1.1.2.length).filter fun u ↦
            ((mdsSurviving q.1.1.2.length q.2 q.1.2.2).map (fun p ↦ q.1.1.2.getD p 0) ++
              (List.range q.1.2.2).flatMap
                (mdsRoundPatch q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1 q.1.2.2 q.2)).any
              fun a ↦ a == u).any fun y ↦ closedAdjBool q.1.1.1.1 q.1.1.1.2 x y)
      encMDSCtx encBool := by
    refine ComputableInPolyTime.allWithInput hvRange ?_
    have hr1 := ComputableInPolyTime.fst encMDSCtx encUnary
    have hr2 := ComputableInPolyTime.snd encMDSCtx encUnary
    refine ComputableInPolyTime.anyWithInput (hdedup.comp hr1) ?_
    have hs1 := ComputableInPolyTime.fst (encPair encMDSCtx encUnary) encUnary
    have hs2 := ComputableInPolyTime.snd (encPair encMDSCtx encUnary) encUnary
    exact computableInPolyTime_closedAdjBool.comp
      ((hGvs.comp (hr1.comp hs1)).prod ((hr2.comp hs1).prod hs2))
  exact hdom.ite' hdedup hvRange

private theorem length_encList_unary_le' (l : List ℕ) (B : ℕ) (hl : ∀ a ∈ l, a ≤ B) :
    (encList encUnary l).length ≤ l.length * (2 * B + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := hl a (List.mem_cons_self ..)
    have htl := ih fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.sum_cons, List.length_cons, encUnary_apply,
      List.length_replicate] at htl ⊢
    nlinarith

private theorem mdsCandIdx_spec (G : Cslib.Complexity.Graph) (vs copies : List ℕ) (t₀ : ℕ)
    (bits : List Bool) (L : ℕ) :
    let c := mdsCandIdx G vs copies t₀ bits L
    c.Nodup ∧ c.length ≤ vs.length ∧ (∀ u ∈ c, u < vs.length) ∧
      ∀ x < vs.length, ∃ y ∈ c, closedAdjBool G vs x y = true := by
  dsimp only [mdsCandIdx]
  set raw := (mdsSurviving copies.length bits L).map (fun p ↦ copies.getD p 0) ++
    (List.range L).flatMap (mdsRoundPatch G vs copies t₀ L bits)
  set dedup := (List.range vs.length).filter fun u ↦ raw.any fun a ↦ a == u
  split_ifs with hdom
  · refine ⟨List.Nodup.filter _ List.nodup_range,
      (List.length_filter_le _ _).trans (by simp),
      fun u hu ↦ List.mem_range.mp (List.mem_filter.mp hu).1,
      fun x hx ↦ ?_⟩
    have hx' := (List.all_eq_true.mp hdom) x (List.mem_range.mpr hx)
    exact List.any_eq_true.mp hx'
  · refine ⟨List.nodup_range, by simp, fun u hu ↦ List.mem_range.mp hu,
      fun x hx ↦ ⟨x, List.mem_range.mpr hx, closedAdjBool_self G vs x⟩⟩

private theorem mdsApproxIdx_polyTime_and_spec :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List Bool ↦ mdsApproxIdx p.1 p.2)
      (encPair encGraph encBits) (encList encUnary) ∧
      ∀ (G : Cslib.Complexity.Graph) (bits : List Bool),
        let idx := mdsApproxIdx G bits
        idx.Nodup ∧ idx.length ≤ G.distinctVertices.length ∧
          (∀ u ∈ idx, u < G.distinctVertices.length) ∧
          (∀ x < G.distinctVertices.length, ∃ y ∈ idx,
            closedAdjBool G G.distinctVertices x y = true) ∧
          ∀ L ≤ mdsMaxRounds G,
            idx.length ≤ (mdsCandIdx G G.distinctVertices (gkDualCopies G) (gkDualThresh G)
              bits L).length := by
  let encIn := encPair encGraph encBits
  let Par := (((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ) × List Bool
  let encPar : Par ↪ List Bool :=
    encPair (encPair (encPair (encPair encGraph (encList encNat)) (encList encUnary)) encNat)
      encBits
  let mkPar : Cslib.Complexity.Graph × List Bool → Par :=
    fun p ↦ ((((p.1, p.1.distinctVertices), gkDualCopies p.1), gkDualThresh p.1), p.2)
  have hG := ComputableInPolyTime.fst encGraph encBits
  have hbits := ComputableInPolyTime.snd encGraph encBits
  have hpar : ComputableInPolyTime mkPar encIn encPar :=
    (((hG.prod (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hG)).prod
      (computableInPolyTime_gkDualCopies.comp hG)).prod
      (computableInPolyTime_gkDualThresh.comp hG)).prod hbits
  have hlist : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List Bool ↦ List.range (mdsMaxRounds p.1 + 1))
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (ComputableInPolyTime.unary_add' (computableInPolyTime_mdsMaxRounds.comp hG)
        (ComputableInPolyTime.const 1))
  have hinit : ComputableInPolyTime
      (fun p : Cslib.Complexity.Graph × List Bool ↦ List.range p.1.distinctVertices.length)
      encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length_list encNat).comp
        (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hG))
  have hstep : ComputableInPolyTime
      (fun q : (Par × List ℕ) × ℕ ↦
        let cand := mdsCandIdx q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.2
        if cand.length < q.1.2.length then cand else q.1.2)
      (encPair (encPair encPar (encList encUnary)) encUnary) (encList encUnary) := by
    have hq1 := ComputableInPolyTime.fst (encPair encPar (encList encUnary)) encUnary
    have hq2 := ComputableInPolyTime.snd (encPair encPar (encList encUnary)) encUnary
    have hp := hq1.fst'
    have hbest := hq1.snd'
    have hctx : ComputableInPolyTime
        (fun q : (Par × List ℕ) × ℕ ↦
          ((((q.1.1.1.1.1.1, q.1.1.1.1.1.2), q.1.1.1.1.2), (q.1.1.1.2, q.2)), q.1.1.2))
        (encPair (encPair encPar (encList encUnary)) encUnary) encMDSCtx :=
      ((hp.fst'.fst'.prod (hp.fst'.snd'.prod hq2)).prod hp.snd')
    have hcand := computableInPolyTime_mdsCandIdx.comp hctx
    have hlt := ComputableInPolyTime.unary_lt'
      ((ComputableInPolyTime.length_list encUnary).comp hcand)
      ((ComputableInPolyTime.length_list encUnary).comp hbest)
    simpa only [Function.comp_def, decide_eq_true_eq] using hlt.ite' hcand hbest
  let inv : (Cslib.Complexity.Graph × List Bool) → List ℕ → List ℕ → Prop :=
    fun p consumed best ↦
      best.Nodup ∧ best.length ≤ p.1.distinctVertices.length ∧
      (∀ u ∈ best, u < p.1.distinctVertices.length) ∧
      (∀ x < p.1.distinctVertices.length, ∃ y ∈ best,
        closedAdjBool p.1 p.1.distinctVertices x y = true) ∧
      ∀ L ∈ consumed,
        best.length ≤
          (mdsCandIdx p.1 p.1.distinctVertices (gkDualCopies p.1) (gkDualThresh p.1) p.2 L).length
  have hspec := ComputableInPolyTime.foldlWith_spec
    (encIn := encIn) (encP := encPar) (encA := encUnary) (encL := encList encUnary)
    (encB := encList encUnary)
    (par := mkPar) (list := fun p ↦ List.range (mdsMaxRounds p.1 + 1))
    (init := fun p ↦ List.range p.1.distinctVertices.length)
    (step := fun par best L ↦
      let cand := mdsCandIdx par.1.1.1.1 par.1.1.1.2 par.1.1.2 par.1.2 par.2 L
      if cand.length < best.length then cand else best)
    hpar hlist hinit hstep inv
    (fun p ↦ ⟨List.nodup_range, by simp, fun u hu ↦ List.mem_range.mp hu,
      fun x hx ↦ ⟨x, List.mem_range.mpr hx, closedAdjBool_self _ _ x⟩, fun _ h ↦ by simp at h⟩)
    (fun p consumed best L _ hinv ↦ by
      obtain ⟨hnodup, hlen, hlt, hdom, hmin⟩ := hinv
      dsimp only [inv, mkPar]
      set cand := mdsCandIdx p.1 p.1.distinctVertices (gkDualCopies p.1) (gkDualThresh p.1) p.2 L
      obtain ⟨cnodup, clen, clt, cdom⟩ := mdsCandIdx_spec p.1 p.1.distinctVertices
        (gkDualCopies p.1) (gkDualThresh p.1) p.2 L
      split_ifs with hltc
      · refine ⟨cnodup, clen, clt, cdom, fun L' hL' ↦ ?_⟩
        rcases List.mem_append.mp hL' with h1 | h2
        · exact hltc.le.trans (hmin L' h1)
        · rw [List.mem_singleton.mp h2]
      · refine ⟨hnodup, hlen, hlt, hdom, fun L' hL' ↦ ?_⟩
        rcases List.mem_append.mp hL' with h1 | h2
        · exact hmin L' h1
        · rw [List.mem_singleton.mp h2]; exact Nat.le_of_not_lt hltc)
    (size := fun p ↦ 3 * ((encIn p).length + 1) ^ 2)
    (PolyBounded.of_forall_le 3 2 fun _ ↦ le_rfl)
    (fun p _ best _ hinv ↦ by
      obtain ⟨_, hlen, hlt, _, _⟩ := hinv
      set n := p.1.distinctVertices.length
      have hnL : n ≤ (encIn p).length :=
        p.1.length_distinctVertices_le.trans (length_le_encPair_left encGraph encBits p)
      have h1 := length_encList_unary_le' best n fun u hu ↦ (hlt u hu).le
      have h2 : best.length * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ hlen
      nlinarith)
  have hstepFn : ∀ p : Cslib.Complexity.Graph × List Bool,
      mdsApproxIdx p.1 p.2 =
        (List.range (mdsMaxRounds p.1 + 1)).foldl
          (fun best L ↦
            let cand := mdsCandIdx (mkPar p).1.1.1.1 (mkPar p).1.1.1.2 (mkPar p).1.1.2
              (mkPar p).1.2 (mkPar p).2 L
            if cand.length < best.length then cand else best)
          (List.range p.1.distinctVertices.length) := by
    intro p
    simp only [mdsApproxIdx, mkPar]
  have hfun_eq : (fun p : Cslib.Complexity.Graph × List Bool ↦ mdsApproxIdx p.1 p.2) =
      fun p ↦ (List.range (mdsMaxRounds p.1 + 1)).foldl
        (fun best L ↦
          let cand := mdsCandIdx (mkPar p).1.1.1.1 (mkPar p).1.1.1.2 (mkPar p).1.1.2
            (mkPar p).1.2 (mkPar p).2 L
          if cand.length < best.length then cand else best)
        (List.range p.1.distinctVertices.length) :=
    funext hstepFn
  refine ⟨hfun_eq.symm ▸ hspec.1, fun G bits ↦ ?_⟩
  rw [hstepFn (G, bits)]
  obtain ⟨h1, h2, h3, h4, h5⟩ := hspec.2 (G, bits)
  dsimp only at h5
  exact ⟨h1, h2, h3, h4, fun L hL ↦ h5 L (List.mem_range.mpr (by omega))⟩

/-- Structural invariants of `mdsApproxIdx G bits`: duplicate-free, bounded length, valid vertex
indices, dominating, and minimum length over all `L ≤ mdsMaxRounds G`. -/
theorem mdsApproxIdx_spec (G : Cslib.Complexity.Graph) (bits : List Bool) :
    let idx := mdsApproxIdx G bits
    idx.Nodup ∧ idx.length ≤ G.distinctVertices.length ∧
      (∀ u ∈ idx, u < G.distinctVertices.length) ∧
      (∀ x < G.distinctVertices.length, ∃ y ∈ idx,
        closedAdjBool G G.distinctVertices x y = true) ∧
      ∀ L ≤ mdsMaxRounds G,
        idx.length ≤ (mdsCandIdx G G.distinctVertices (gkDualCopies G) (gkDualThresh G)
          bits L).length :=
  mdsApproxIdx_polyTime_and_spec.2 G bits

private theorem computableInPolyTime_mdsApproxDet :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List Bool ↦ mdsApproxDet p.1 p.2)
      (encPair encGraph encBits) (encList encNat) := by
  unfold mdsApproxDet
  have hvs := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
    (ComputableInPolyTime.fst encGraph encBits)
  exact ComputableInPolyTime.mapWithInput mdsApproxIdx_polyTime_and_spec.1
    (ComputableInPolyTime.listGetDWithInput
      (hvs.comp (ComputableInPolyTime.fst (encPair encGraph encBits) encUnary))
      (ComputableInPolyTime.snd (encPair encGraph encBits) encUnary) 0)

/-- **Strict probabilistic polynomial-time Turing-machine certificate** for `mdsApproxAlg`. -/
theorem isPPTOn_mdsApproxAlg :
    IsPPTOn encGraph (encList encNat) mdsApproxAlg := by
  have h := IsPPTOn.of_seeded computableInPolyTime_mdsRandLen computableInPolyTime_mdsApproxDet
  have hfun : (fun a : Cslib.Complexity.Graph ↦
      (fun w ↦ mdsApproxDet a w) <$> Cslib.BitString.sampleList (mdsRandLen a)) =
      mdsApproxAlg := by
    funext G
    simp only [mdsApproxAlg]
  exact hfun ▸ h

end MDSCore

end Papers.arxiv_2606_31369
