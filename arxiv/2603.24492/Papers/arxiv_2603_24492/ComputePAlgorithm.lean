module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Kratsch, "A faster polynomial-space
   algorithm for Hamiltonian cycle parameterized by treedepth", arXiv:2603.24492v1,
   https://arxiv.org/abs/2603.24492v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24492.ComputePScheme
public import CslibFrontier.Computability.GenericRAM.Native.ExpTimePolySpace
public import CslibFrontier.Computability.GenericRAM.Native.IndexFold
public import CslibFrontier.Computability.GenericRAM.Native.StackRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Native Turing-machine certificate for Algorithm 1 and Theorem `theorem:algorithm:wdpm`

This file compiles `computePScheme` (`ComputePScheme.lean`) into a native multi-tape Turing
machine certificate via `Cslib.Algorithms.StackRecursion.Scheme.certificate`, folds across roots
of the elimination forest via `Cslib.GenericRAM.IndexFold`, and proves **Theorem
`theorem:algorithm:wdpm`** (`main.tex:601-604`).

## Main definitions

* `Papers.arxiv_2603_24492.computePRootCert`, `computeForestPolyCert`, `wdpmAlgo`,
  `wdpmCertificate`: native certificates for single-root `ComputeP`, forest product, and
  weighted consistent-matching counting.

## Main results

* `Papers.arxiv_2603_24492.computePRootCert_factorTimePolySpace`,
  `computeForestPolyCert_factorTimePolySpace`, `wdpmCertificate_factorTimePolySpace`: factored
  `4 ^ τ · poly(|input|)` time and polynomial space bounds.
* `Papers.arxiv_2603_24492.theorem_algorithm_wdpm`: **Theorem `theorem:algorithm:wdpm`**
  (`main.tex:601-604`).
-/

public section

namespace Papers.arxiv_2603_24492

open Cslib.Algorithms.StackRecursion Cslib.Complexity Cslib.GenericRAM
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- File-local decidable adjacency instance for `UGraphInstance.graph`. -/
local instance instDecidableRelUGraphAlg (G : UGraphInstance) : DecidableRel G.graph.Adj :=
  ugraphDecidableAdj G

/-! ### Compiled `ComputeP` certificate with `FactorTimePolySpace (4 ^ τ)` -/

/-- Canonical empty valid graph (0 vertices) used as a 1-step leaf fallback on malformed inputs. -/
@[expose]
def emptyUGraph : UGraphInstance where
  n := 0
  adj u := Fin.elim0 u
  symm u := Fin.elim0 u
  loopless u := Fin.elim0 u

/-- Canonical empty valid elimination forest input. -/
@[expose]
def emptyElimForest : ElimForestInput := ⟨emptyUGraph, []⟩

/-- The canonical empty elimination forest input has `tauEst = 0`. -/
theorem tauEst_emptyElimForest : tauEst emptyElimForest = 0 :=
  tauEst_eq_zero_of_n_eq_zero rfl

/-- Canonical empty valid `ComputePCtx`. -/
@[expose]
def emptyComputePCtx : ComputePCtx := ((emptyElimForest, []), ((0, 0), (0, 0)))

/-- Canonical 1-step fallback leaf node. -/
@[expose]
def emptyValidNode : NodeX := (emptyComputePCtx, (0, []))

/-- Root node passed to `computePScheme` on `(ctx, r)`. -/
@[expose]
def computePRootNode (q : ComputePCtx × ℕ) : NodeX :=
  if isValidElimForestBool q.1.1.1 && decide (q.2 < q.1.1.1.graph.n) then
    (q.1, (q.2, List.replicate (2 * q.1.1.1.graph.n) false))
  else emptyValidNode

/-- Binary clock fuel `2 * (n * 4 ^ tauEst + 1)` for `computePScheme.run`. -/
@[expose]
def computePFuel (q : ComputePCtx × ℕ) : ℕ :=
  2 * (q.1.1.1.graph.n * 2 ^ (2 * tauEst q.1.1.1) + 1)

theorem computePRootNode_polyTime :
    ComputableInPolyTime computePRootNode (encPair encComputePCtx encUnary) encNodeX := by
  unfold computePRootNode
  let enc := encPair encComputePCtx encUnary
  have hctx : ComputableInPolyTime (fun q : ComputePCtx × ℕ => q.1) enc encComputePCtx := fst _ _
  have hr : ComputableInPolyTime (fun q : ComputePCtx × ℕ => q.2) enc encUnary := snd _ _
  have hef := hctx.fst'.fst'
  have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
  have hcond := bool_and' (isValidElimForestBool_polyTime.comp hef) (unary_lt' hr hn)
  have h2n := unary_mul.comp ((const 2).prod hn)
  have hmask := replicate h2n (const (encOut := encBool) false)
  have hbranch := hcond.ite' (hctx.prod (hr.prod hmask)) (const (encOut := encNodeX) emptyValidNode)
  exact hbranch.of_enc_eq fun _ => by simp only [Function.comp_apply]

theorem computePFuel_polyTime :
    ComputableInPolyTime computePFuel (encPair encComputePCtx encUnary) encNat := by
  unfold computePFuel
  let enc := encPair encComputePCtx encUnary
  have hef := (fst encComputePCtx encUnary).fst'.fst'
  have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
  have htau := tauEst_polyTime.comp hef
  have h2tau := unary_mul.comp ((const 2).prod htau)
  have hpow := binary_two_pow.comp h2tau
  have hmul := binary_mul' (unary_to_binary.comp hn) hpow
  exact binary_mul' (const 2) (binary_add' hmul (const 1))

/-- Native certificate for computing `P_{(r)}(∅)` via `computePScheme.certificate`. -/
noncomputable def computePRootCert :
    NativeCertificate (computePScheme.run computePFuel computePRootNode)
      (encPair encComputePCtx encUnary) (encOption (encList encIntBin)) :=
  computePScheme.certificate computePScheme_polyTime
    (NativeCertificate.ofPolyTime computePScheme_leaf_polyTime)
    (NativeCertificate.ofPolyTime computePFuel_polyTime)
    (NativeCertificate.ofPolyTime computePRootNode_polyTime)

/-- Helper: `n ≤ (encComputePCtx ctx).length`. -/
private theorem graphN_le_encComputePCtx (ctx : ComputePCtx) :
    ctx.1.1.graph.n ≤ (encComputePCtx ctx).length := by
  have h1 : (encUGraph ctx.1.1.graph).length =
      ctx.1.1.graph.n + 1 + ctx.1.1.graph.n * ctx.1.1.graph.n := ctx.1.1.graph.length_encode
  have h2 : (encUGraph ctx.1.1.graph).length ≤ (encElimForestInput ctx.1.1).length := by
    rw [encElimForestInput_apply, length_encPair]
    dsimp only
    omega
  have h3 := length_encElimForestInput_le_encComputePCtx ctx
  omega

/-- Clean polynomial bound `F = 150 * L ^ 10 + 100` for `computePInv ctx`. -/
private theorem computePInv_length_bound' (ctx : ComputePCtx) :
    let L := (encComputePCtx ctx).length + 1
    let F := 150 * L ^ 10 + 100
    (∀ x, (computePInv ctx).node x → (encNodeX x).length ≤ F) ∧
    (∀ x a, (computePInv ctx).frame x a → (encPair encNodeX encComputePAcc (x, a)).length ≤ F) ∧
    (∀ y, (computePInv ctx).value y → (encList encIntBin y).length ≤ F) := by
  intro L F
  have hn : ctx.1.1.graph.n ≤ L := (graphN_le_encComputePCtx ctx).trans (Nat.le_succ _)
  have hD : dimsSize ctx.2 ≤ L ^ 4 := by
    refine (dimsSize_le_pow_enc ctx.2).trans (Nat.pow_le_pow_left ?_ 4)
    have := length_encPolyDims_le_encComputePCtx ctx
    omega
  have hs : (dimsSize ctx.2).size ≤ L ^ 4 := (Nat.size_le_self _).trans hD
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hL_pow : ∀ a b : ℕ, a ≤ b → L ^ a ≤ L ^ b := fun a b hab => Nat.pow_le_pow_right hL1 hab
  have hnode_le : ∀ x, (computePInv ctx).node x → (encNodeX x).length ≤ 14 * L + 2 := by
    intro x ⟨hx1, hv, hJlen⟩
    have hJenc : (encList encBool x.2.2).length = 3 * x.2.2.length := by
      rw [length_encList]
      have hmap : x.2.2.map (fun b => 2 * (encBool b).length + 1) =
          List.replicate x.2.2.length 3 := by
        induction x.2.2 with
        | nil => rfl
        | cons b bs ih =>
          simp only [List.map_cons, List.length_cons, List.replicate_succ, ih]
          cases b <;> rfl
      rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
    rw [length_encNodeX, hx1, hJenc, hJlen]
    dsimp only [L]
    omega
  have hval_le : ∀ y, (computePInv ctx).value y → (encList encIntBin y).length ≤ 15 * L ^ 6 := by
    intro y ⟨hlen, hbits⟩
    have hB : valBitBound ctx.1.1.graph.n ≤ 5 * L ^ 2 + 1 := valBitBound_le_sq hn hL1
    have h1 := length_encList_of_polyBoundedBits hlen (polyBoundedBits_mono hbits hB)
    have h46 := hL_pow 4 6 (by omega)
    calc (encList encIntBin y).length
        ≤ dimsSize ctx.2 * (2 * (5 * L ^ 2 + 1) + 3) := h1
      _ ≤ L ^ 4 * (10 * L ^ 2 + 5) := Nat.mul_le_mul hD (by omega)
      _ = 10 * L ^ 6 + 5 * L ^ 4 := by ring
      _ ≤ 15 * L ^ 6 := by omega
  have h110 : L ≤ L ^ 10 := by simpa using hL_pow 1 10 (by omega)
  have h610 := hL_pow 6 10 (by omega)
  refine ⟨fun x hx => (hnode_le x hx).trans (by dsimp only [F]; omega), fun x a hf => ?_,
    fun y hy => (hval_le y hy).trans (by dsimp only [F]; omega)⟩
  rcases hf with ⟨hx1, hv, hJlen, hj, hc, hsumL, hprodL, hprodB, hsumB⟩
  have hnode := hnode_le x ⟨hx1, hv, hJlen⟩
  have h910 := hL_pow 9 10 (by omega)
  have hBprod : prodBitBound ctx.1.1.graph.n (dimsSize ctx.2).size a.1.2 ≤ 11 * L ^ 5 :=
    prodBitBound_le hn (hc.trans hn) hs hL1
  have hBsum : sumBitBound ctx.1.1.graph.n (dimsSize ctx.2).size a.1.1 ≤ 15 * L ^ 5 :=
    sumBitBound_le hn hj hs hL1
  have hsumEnc : (encList encIntBin a.2.1).length ≤ 33 * L ^ 9 := by
    have h1 := length_encList_of_polyBoundedBits hsumL (polyBoundedBits_mono hsumB hBsum)
    have h49 := hL_pow 4 9 (by omega)
    calc (encList encIntBin a.2.1).length
        ≤ dimsSize ctx.2 * (2 * (15 * L ^ 5) + 3) := h1
      _ ≤ L ^ 4 * (30 * L ^ 5 + 3) := Nat.mul_le_mul hD (by omega)
      _ = 30 * L ^ 9 + 3 * L ^ 4 := by ring
      _ ≤ 33 * L ^ 9 := by omega
  have hprodEnc : (encList encIntBin a.2.2).length ≤ 25 * L ^ 9 := by
    have h1 := length_encList_of_polyBoundedBits hprodL (polyBoundedBits_mono hprodB hBprod)
    have h49 := hL_pow 4 9 (by omega)
    calc (encList encIntBin a.2.2).length
        ≤ dimsSize ctx.2 * (2 * (11 * L ^ 5) + 3) := h1
      _ ≤ L ^ 4 * (22 * L ^ 5 + 3) := Nat.mul_le_mul hD (by omega)
      _ = 22 * L ^ 9 + 3 * L ^ 4 := by ring
      _ ≤ 25 * L ^ 9 := by omega
  have haccLen : (encComputePAcc a).length ≤ 95 * L ^ 10 + 25 := by
    rw [length_encComputePAcc]
    omega
  rw [length_encPair]
  dsimp only [F]
  omega

/-- Exact value of `computePScheme.run computePFuel computePRootNode (ctx, r)` on valid inputs. -/
theorem computePRoot_spec {ctx : ComputePCtx} (hef : ctx.1.1.IsValid) (r : Fin ctx.1.1.graph.n) :
    let ef := ctx.1.1
    let T := ef.elimForest hef
    let w : Sym2 (Fin ef.graph.n) → ℕ :=
      Sym2.lift ⟨fun a b => rawEdgeWeight ef.graph.n ctx.1.2 a.1 b.1,
        fun a b => rawEdgeWeight_comm ef.graph.n ctx.1.2 a.1 b.1⟩
    ∃ y : List ℤ,
      computePScheme.run computePFuel computePRootNode (ctx, r.1) = some y ∧
      PolyAgrees ctx.2 y (polyP T w r ∅) ∧
      (computePInv ctx).value y := by
  intro ef T w
  have hrlt : r.1 < ef.graph.n := r.isLt
  have hcond : (isValidElimForestBool ef && decide (r.1 < ef.graph.n)) = true := by
    simp [(isValidElimForestBool_iff ef).mpr hef, hrlt]
  have hroot : computePRootNode (ctx, r.1) =
      (ctx, (r.1, List.replicate (2 * ef.graph.n) false)) := by
    change (if isValidElimForestBool ef && decide (r.1 < ef.graph.n) then _ else _) = _
    rw [hcond]
    rfl
  have hmask : maskToFinset ef.graph.n (List.replicate (2 * ef.graph.n) false) = ∅ :=
    maskToFinset_replicate_false ef.graph.n
  obtain ⟨y, h, heval, hagr, _⟩ :=
    eval_computePScheme hef T.depth r (List.replicate (2 * ef.graph.n) false) (Nat.sub_le _ _)
      (List.length_replicate ..) (by rw [hmask]; exact Finset.empty_subset _)
  rw [hmask] at hagr
  have hfuel : 2 * subtreeNodeCount T.toRootedForest r - 1 ≤ computePFuel (ctx, r.1) := by
    have hN := subtreeNodeCount_le T.toRootedForest r
    rw [Fintype.card_fin] at hN
    change 2 * subtreeNodeCount T.toRootedForest r - 1 ≤
      2 * (ef.graph.n * 2 ^ (2 * tauEst ef) + 1)
    rw [tauEst_eq_depth hef, show (2 : ℕ) ^ (2 * T.depth) = 4 ^ T.depth by
      rw [pow_mul]; norm_num]
    omega
  refine ⟨y, ?_, hagr, heval.2.1⟩
  rw [← hroot] at heval
  exact Scheme.run_eq_some heval hfuel

private theorem fuel_encNat_length_le {n τ L : ℕ} (hn : n ≤ L) (htau : τ ≤ L + 1) :
    (encNat (2 * (n * 2 ^ (2 * τ) + 1))).length ≤ 4 * L + 10 := by
  have h1 : n < 2 ^ L := hn.trans_lt Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * τ) ≤ 2 ^ (2 * L + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : n * 2 ^ (2 * τ) < 2 ^ (3 * L + 2) := by
    calc n * 2 ^ (2 * τ)
        < 2 ^ L * 2 ^ (2 * L + 2) := Nat.mul_lt_mul_of_lt_of_le' h1 h2 (by positivity)
      _ = 2 ^ (3 * L + 2) := by rw [← pow_add, show L + (2 * L + 2) = 3 * L + 2 by omega]
  have h4 : 2 * (n * 2 ^ (2 * τ) + 1) < 2 ^ (4 * L + 10) := by
    have hp1 : 1 ≤ 2 ^ (3 * L + 2) := Nat.one_le_two_pow
    have hp2 : 2 * (2 ^ (3 * L + 2) + 1) ≤ 2 ^ (3 * L + 4) := by
      have hpow : 2 ^ (3 * L + 4) = 2 ^ (3 * L + 2) * 4 := by
        rw [show 3 * L + 4 = (3 * L + 2) + 2 by omega, pow_add]; norm_num
      omega
    have hp3 : 2 ^ (3 * L + 4) < 2 ^ (4 * L + 10) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hsize : (2 * (n * 2 ^ (2 * τ) + 1)).size ≤ 4 * L + 10 := Nat.size_le.mpr h4
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact hsize

/-- **`computePRootCert` runs in time `4 ^ tauEst · poly(|input|)` and polynomial space** on EVERY
input `(ctx, r)` (valid or malformed). -/
theorem computePRootCert_factorTimePolySpace :
    computePRootCert.FactorTimePolySpace (fun q => 4 ^ tauEst q.1.1.1) := by
  obtain ⟨K, hK⟩ := computePScheme.certificate_le computePScheme_polyTime
    (NativeCertificate.ofPolyTime computePScheme_leaf_polyTime)
  have hleafPoly := NativeCertificate.ofPolyTime_isPolynomial computePScheme_leaf_polyTime
  obtain ⟨cLT, dLT, hLT⟩ := hleafPoly.1.exists_le
  obtain ⟨cLS, dLS, hLS⟩ := hleafPoly.2.exists_le
  have hfuelPoly := NativeCertificate.ofPolyTime_isPolynomial computePFuel_polyTime
  have hrootPoly := NativeCertificate.ofPolyTime_isPolynomial computePRootNode_polyTime
  let enc := encPair encComputePCtx encUnary
  let Lq (q : ComputePCtx × ℕ) : ℕ := (enc q).length + 1
  have hLctx (q : ComputePCtx × ℕ) : (encComputePCtx q.1).length + 1 ≤ Lq q := by
    simp only [Lq, enc, length_encPair]; omega
  let Fq (q : ComputePCtx × ℕ) : ℕ :=
    max (150 * (Lq q) ^ 10 + 100) ((encNodeX emptyValidNode).length +
      (encList encIntBin (computePScheme.leaf emptyValidNode)).length + 1)
  let TLq (q : ComputePCtx × ℕ) : ℕ := cLT * (Fq q + 1) ^ dLT
  let SLq (q : ComputePCtx × ℕ) : ℕ := cLS * (Fq q + 1) ^ dLS
  have hFq_poly : PolyBounded (fun q : ComputePCtx × ℕ => (enc q).length) Fq := by
    have h1 : PolyBounded (fun q : ComputePCtx × ℕ => (enc q).length)
        (fun q => 150 * (Lq q) ^ 10 + 100) :=
      ((PolyBounded.const 150).mul ((PolyBounded.self.add (.const 1)).pow 10)).add (.const 100)
    have h2 : PolyBounded (fun q : ComputePCtx × ℕ => (enc q).length)
        (fun _ => (encNodeX emptyValidNode).length +
          (encList encIntBin (computePScheme.leaf emptyValidNode)).length + 1) :=
      .const _
    exact (h1.add h2).mono fun q => by dsimp only [Fq]; omega
  have hTL_poly : PolyBounded (fun q : ComputePCtx × ℕ => (enc q).length) TLq :=
    (PolyBounded.const cLT).mul ((hFq_poly.add (.const 1)).pow dLT)
  have hSL_poly : PolyBounded (fun q : ComputePCtx × ℕ => (enc q).length) SLq :=
    (PolyBounded.const cLS).mul ((hFq_poly.add (.const 1)).pow dLS)
  have hfuelLen : ∀ q : ComputePCtx × ℕ, (encNat (computePFuel q)).length ≤ 4 * Lq q + 10 := by
    intro q
    have hn : q.1.1.1.graph.n ≤ Lq q := (graphN_le_encComputePCtx q.1).trans (by
      have := hLctx q; omega)
    have htau : tauEst q.1.1.1 ≤ Lq q + 1 := (tauEst_le_n q.1.1.1).trans (by omega)
    exact fuel_encNat_length_le hn htau
  let Tpoly (q : ComputePCtx × ℕ) : ℕ :=
    (NativeCertificate.ofPolyTime computePFuel_polyTime).time q +
    (NativeCertificate.ofPolyTime computePRootNode_polyTime).time q +
    2 * (enc q).length +
    (2 * Lq q + 4) *
      (K * ((Lq q + 1) * (Fq q + 1)) ^ K + TLq q + (4 * Lq q + 11) ^ 2)
  let Spoly (q : ComputePCtx × ℕ) : ℕ :=
    (NativeCertificate.ofPolyTime computePFuel_polyTime).space q +
    (NativeCertificate.ofPolyTime computePRootNode_polyTime).space q +
    2 * (enc q).length +
    K * ((Lq q + 1) * (Fq q + 1)) ^ K + SLq q + (4 * Lq q + 10)
  have hLq_poly : PolyBounded (fun q : ComputePCtx × ℕ => (enc q).length) Lq :=
    PolyBounded.self.add (.const 1)
  have hT_poly : PolyBounded (fun q : ComputePCtx × ℕ => (enc q).length) Tpoly := by
    have hKterm : PolyBounded (fun q : ComputePCtx × ℕ => (enc q).length)
        (fun q => K * ((Lq q + 1) * (Fq q + 1)) ^ K) :=
      (PolyBounded.const K).mul (((hLq_poly.add (.const 1)).mul (hFq_poly.add (.const 1))).pow K)
    have hclock : PolyBounded (fun q : ComputePCtx × ℕ => (enc q).length)
        (fun q => (4 * Lq q + 11) ^ 2) :=
      (((PolyBounded.const 4).mul hLq_poly).add (.const 11)).pow 2
    exact ((hfuelPoly.1.add hrootPoly.1).add ((PolyBounded.const 2).mul PolyBounded.self)).add
      ((((PolyBounded.const 2).mul hLq_poly).add (.const 4)).mul
        ((hKterm.add hTL_poly).add hclock))
  have hS_poly : PolyBounded (fun q : ComputePCtx × ℕ => (enc q).length) Spoly := by
    have hKterm : PolyBounded (fun q : ComputePCtx × ℕ => (enc q).length)
        (fun q => K * ((Lq q + 1) * (Fq q + 1)) ^ K) :=
      (PolyBounded.const K).mul (((hLq_poly.add (.const 1)).mul (hFq_poly.add (.const 1))).pow K)
    exact ((((hfuelPoly.2.add hrootPoly.2).add ((PolyBounded.const 2).mul PolyBounded.self)).add
      hKterm).add hSL_poly).add (((PolyBounded.const 4).mul hLq_poly).add (.const 10))
  have hboth : ∀ q : ComputePCtx × ℕ,
      computePRootCert.time q ≤ 4 ^ tauEst q.1.1.1 * Tpoly q ∧
      computePRootCert.space q ≤ Spoly q := by
    intro q
    have hpow_pos : 1 ≤ 4 ^ tauEst q.1.1.1 := Nat.one_le_pow _ _ (by omega)
    have hfuel_le : computePFuel q + 1 ≤ (2 * Lq q + 4) * 4 ^ tauEst q.1.1.1 := by
      unfold computePFuel
      rw [show (2 : ℕ) ^ (2 * tauEst q.1.1.1) = 4 ^ tauEst q.1.1.1 by
        rw [pow_mul]; norm_num]
      have hn : q.1.1.1.graph.n ≤ Lq q := (graphN_le_encComputePCtx q.1).trans (by
        have := hLctx q; omega)
      nlinarith
    have hfl := hfuelLen q
    have hclock_le : ((encNat (computePFuel q)).length + 1) ^ 2 ≤ (4 * Lq q + 11) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    by_cases hcond : (isValidElimForestBool q.1.1.1 && decide (q.2 < q.1.1.1.graph.n)) = true
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hef : q.1.1.1.IsValid := (isValidElimForestBool_iff _).mp hcond.1
      have hroot : computePRootNode q =
          (q.1, (q.2, List.replicate (2 * q.1.1.1.graph.n) false)) := by
        simp [computePRootNode, (isValidElimForestBool_iff _).mpr hef, hcond.2]
      obtain ⟨y, hH, heval, _, hhle⟩ :=
        eval_computePScheme hef (q.1.1.1.elimForest hef).depth ⟨q.2, hcond.2⟩
          (List.replicate (2 * q.1.1.1.graph.n) false) (Nat.sub_le _ _)
          (List.length_replicate ..)
          (by rw [maskToFinset_replicate_false]; exact Finset.empty_subset _)
      rw [← hroot] at heval
      obtain ⟨hbN, hbF, hbV⟩ := computePInv_length_bound' q.1
      have hFq_ge : 150 * ((encComputePCtx q.1).length + 1) ^ 10 + 100 ≤ Fq q := by
        have hp := Nat.pow_le_pow_left (hLctx q) 10
        exact le_trans (by omega) (le_max_left _ _)
      have hres := hK (NativeCertificate.ofPolyTime computePFuel_polyTime)
        (NativeCertificate.ofPolyTime computePRootNode_polyTime)
        (computePInv q.1) (Fq q) (TLq q) (SLq q)
        (fun x hx => by
          have hlen := (hbN x hx).trans hFq_ge
          refine ⟨hlen, fun _ => ⟨(hLT x).trans ?_, (hLS x).trans ?_⟩⟩
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        (fun x a hf => (hbF x a hf).trans hFq_ge)
        (fun y hy => (hbV y hy).trans hFq_ge)
        q y _ hH heval
      have hH_le : hH ≤ Lq q := by
        have hdepth : (q.1.1.1.elimForest hef).depth ≤ q.1.1.1.graph.n + 1 := by
          rw [← tauEst_eq_depth hef]; exact tauEst_le_n _
        have hn : q.1.1.1.graph.n ≤ (encComputePCtx q.1).length := graphN_le_encComputePCtx q.1
        have := hLctx q
        omega
      have hKpow : K * ((hH + 1) * (Fq q + 1)) ^ K ≤ K * ((Lq q + 1) * (Fq q + 1)) ^ K :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)
      have hstep_le : K * ((hH + 1) * (Fq q + 1)) ^ K + TLq q +
          ((encNat (computePFuel q)).length + 1) ^ 2 ≤
          K * ((Lq q + 1) * (Fq q + 1)) ^ K + TLq q + (4 * Lq q + 11) ^ 2 := by omega
      have hmul := Nat.mul_le_mul hfuel_le hstep_le
      change computePRootCert.time q ≤
          (NativeCertificate.ofPolyTime computePFuel_polyTime).time q +
            (NativeCertificate.ofPolyTime computePRootNode_polyTime).time q +
            2 * (enc q).length +
            (computePFuel q + 1) *
              (K * ((hH + 1) * (Fq q + 1)) ^ K + TLq q +
                ((encNat (computePFuel q)).length + 1) ^ 2) ∧
        computePRootCert.space q ≤
          (NativeCertificate.ofPolyTime computePFuel_polyTime).space q +
            (NativeCertificate.ofPolyTime computePRootNode_polyTime).space q +
            2 * (enc q).length + K * ((hH + 1) * (Fq q + 1)) ^ K + SLq q +
            (encNat (computePFuel q)).length at hres
      refine ⟨?_, hres.2.trans (by dsimp only [Spoly]; omega)⟩
      dsimp only [Tpoly]
      have h1 := hres.1
      nlinarith
    · have hroot : computePRootNode q = emptyValidNode := by
        simp [computePRootNode, Bool.eq_false_iff.mpr hcond]
      let Inv0 : Invariant NodeX ComputePAcc (List ℤ) :=
        { node := fun x => x = emptyValidNode
          frame := fun _ _ => False
          value := fun y => y = computePScheme.leaf emptyValidNode }
      have hisLeaf : computePScheme.isLeaf emptyValidNode = true :=
        computePScheme_isLeaf_of_n_eq_zero rfl
      have heval : computePScheme.Eval Inv0 (computePRootNode q)
          (computePScheme.leaf emptyValidNode) 1 0 := by
        rw [hroot]
        exact Scheme.Eval.leaf rfl hisLeaf rfl
      have hres := hK (NativeCertificate.ofPolyTime computePFuel_polyTime)
        (NativeCertificate.ofPolyTime computePRootNode_polyTime)
        Inv0 (Fq q) (TLq q) (SLq q)
        (fun x hx => by
          subst hx
          have hlen : (encNodeX emptyValidNode).length ≤ Fq q :=
            le_trans (by omega) (le_max_right _ _)
          refine ⟨hlen, fun _ => ⟨(hLT emptyValidNode).trans ?_, (hLS emptyValidNode).trans ?_⟩⟩
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        (fun _ _ hf => False.elim hf)
        (fun y hy => by subst hy; exact le_trans (by omega) (le_max_right _ _))
        q _ 1 0 heval
      have hKpow : K * ((0 + 1) * (Fq q + 1)) ^ K ≤ K * ((Lq q + 1) * (Fq q + 1)) ^ K :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _)
      have hstep_le : K * ((0 + 1) * (Fq q + 1)) ^ K + TLq q +
          ((encNat (computePFuel q)).length + 1) ^ 2 ≤
          K * ((Lq q + 1) * (Fq q + 1)) ^ K + TLq q + (4 * Lq q + 11) ^ 2 := by omega
      have hmul := Nat.mul_le_mul hfuel_le hstep_le
      change computePRootCert.time q ≤
          (NativeCertificate.ofPolyTime computePFuel_polyTime).time q +
            (NativeCertificate.ofPolyTime computePRootNode_polyTime).time q +
            2 * (enc q).length +
            (computePFuel q + 1) *
              (K * ((0 + 1) * (Fq q + 1)) ^ K + TLq q +
                ((encNat (computePFuel q)).length + 1) ^ 2) ∧
        computePRootCert.space q ≤
          (NativeCertificate.ofPolyTime computePFuel_polyTime).space q +
            (NativeCertificate.ofPolyTime computePRootNode_polyTime).space q +
            2 * (enc q).length + K * ((0 + 1) * (Fq q + 1)) ^ K + SLq q +
            (encNat (computePFuel q)).length at hres
      refine ⟨?_, hres.2.trans (by dsimp only [Spoly]; omega)⟩
      dsimp only [Tpoly]
      have h1 := hres.1
      nlinarith
  exact NativeCertificate.FactorTimePolySpace.of_polyBounded hT_poly
    (hS_poly.mono fun q => (hboth q).2) (fun q => (hboth q).1)

/-! ### Forest-level product via `IndexFold` and Theorem `theorem:algorithm:wdpm` -/

/-- Compute `P_{(r)}(∅)` returning `polyZero` if `computePScheme.run` returns `none`. -/
@[expose]
def computePRootPoly (q : ComputePCtx × ℕ) : List ℤ :=
  (computePScheme.run computePFuel computePRootNode q).getD (polyZero q.1.2)

/-- One step of multiplying the running forest polynomial by `P_{(roots[i])}(∅)`. -/
@[expose]
def forestFoldBody (p : ℕ × (ComputePCtx × List ℤ)) : ComputePCtx × List ℤ :=
  let i := p.1
  let ctx := p.2.1
  let acc := p.2.2
  let rs := rootsList ctx.1.1
  let r := rs.getD i 0
  let pr := computePRootPoly (ctx, r)
  (ctx, polyMul ctx.2 acc pr)

/-- Forest-level polynomial `∏_{r ∈ roots(T)} P_{(r)}(∅)` truncated to `ctx.2`. -/
@[expose]
def computeForestPoly (ctx : ComputePCtx) : List ℤ :=
  (IndexFold.run forestFoldBody (rootsList ctx.1.1).length (ctx, polyOne ctx.2)).2.2

/-- Native certificate for `computePRootPoly`. -/
noncomputable def computePRootPolyCert :
    NativeCertificate computePRootPoly (encPair encComputePCtx encUnary) (encList encIntBin) :=
  let hgetD : ComputableInPolyTime
      (fun p : (ComputePCtx × ℕ) × Option (List ℤ) => p.2.getD (polyZero p.1.1.2))
      (encPair (encPair encComputePCtx encUnary) (encOption (encList encIntBin)))
      (encList encIntBin) :=
    optionGetDWithInput (snd _ _) (polyZero_polyTime.comp (fst _ _).fst'.snd')
  (NativeCertificate.ofPolyTime hgetD).comp
    ((NativeCertificate.ofPolyTime id').prod computePRootCert)

theorem computePRootPolyCert_factorTimePolySpace :
    computePRootPolyCert.FactorTimePolySpace (fun q => 4 ^ tauEst q.1.1.1) := by
  have hprod := (NativeCertificate.FactorTimePolySpace.ofPolyTime
    (id' (encIn := encPair encComputePCtx encUnary))).prod computePRootCert_factorTimePolySpace
  have hmono := hprod.mono_const 2 (K' := fun q => 4 ^ tauEst q.1.1.1) fun q => by
    have := Nat.one_le_pow (tauEst q.1.1.1) 4 (by omega); omega
  exact hmono.comp_ofPolyTime (fun q => Nat.one_le_pow _ _ (by omega)) _

/-- Native certificate for `forestFoldBody`. -/
noncomputable def forestFoldBodyCert :
    NativeCertificate forestFoldBody
      (encPair encNat (encPair encComputePCtx (encList encIntBin)))
      (encPair encComputePCtx (encList encIntBin)) :=
  let enc := encPair encNat (encPair encComputePCtx (encList encIntBin))
  let hprep : ComputableInPolyTime
      (fun p : ℕ × (ComputePCtx × List ℤ) =>
        (p.2, (p.2.1, (rootsList p.2.1.1.1).getD (min p.2.1.1.1.graph.n p.1) 0)))
      enc
      (encPair (encPair encComputePCtx (encList encIntBin)) (encPair encComputePCtx encUnary)) := by
    have hi : ComputableInPolyTime (fun p : ℕ × (ComputePCtx × List ℤ) => p.1) enc encNat :=
      fst _ _
    have hp2 : ComputableInPolyTime (fun p : ℕ × (ComputePCtx × List ℤ) => p.2)
        enc (encPair encComputePCtx (encList encIntBin)) := snd _ _
    have hctx := hp2.fst'
    have hef := hctx.fst'.fst'
    have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
    have hrs := rootsList_polyTime.comp hef
    have hiU := binary_min_unary' hn hi
    have hr := listGetDWithInput hrs hiU 0
    exact (hp2.prod (hctx.prod hr)).of_enc_eq fun _ => by simp only [Function.comp_apply]
  let encPost := encPair (encPair encComputePCtx (encList encIntBin)) (encList encIntBin)
  let hpost : ComputableInPolyTime
      (fun q : (ComputePCtx × List ℤ) × List ℤ => (q.1.1, polyMul q.1.1.2 q.1.2 q.2))
      encPost
      (encPair encComputePCtx (encList encIntBin)) := by
    have h1 := fst (encPair encComputePCtx (encList encIntBin)) (encList encIntBin)
    have h2 := snd (encPair encComputePCtx (encList encIntBin)) (encList encIntBin)
    exact (h1.fst'.prod (polyMul_polyTime.comp
      (h1.fst'.snd'.prod (h1.snd'.prod h2)))).of_enc_eq fun _ => by simp only [Function.comp_apply]
  let hpair : NativeCertificate
      (fun p : ℕ × (ComputePCtx × List ℤ) =>
        (p.2, computePRootPoly (p.2.1, (rootsList p.2.1.1.1).getD (min p.2.1.1.1.graph.n p.1) 0)))
      enc encPost :=
    ((NativeCertificate.ofPolyTime (fst _ _)).prod
      (computePRootPolyCert.comp (NativeCertificate.ofPolyTime (snd _ _)))).comp
      (NativeCertificate.ofPolyTime hprep)
  ((NativeCertificate.ofPolyTime hpost).comp hpair).congr fun ⟨i, ctx, acc⟩ => by
    dsimp only [Function.comp_apply, forestFoldBody]
    have hlen : (rootsList ctx.1.1).length ≤ ctx.1.1.graph.n := rootsList_length_le _
    by_cases hilt : i < ctx.1.1.graph.n
    · rw [Nat.min_eq_right (Nat.le_of_lt hilt)]
    · have h1 : (rootsList ctx.1.1).getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      have h2 : (rootsList ctx.1.1).getD (min ctx.1.1.graph.n i) 0 = 0 := by
        rw [Nat.min_eq_left (Nat.le_of_not_lt hilt), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none hlen]; rfl
      rw [h1, h2]

theorem forestFoldBodyCert_factorTimePolySpace :
    forestFoldBodyCert.FactorTimePolySpace (fun p => 4 ^ tauEst p.2.1.1.1) := by
  unfold forestFoldBodyCert
  dsimp only
  refine NativeCertificate.FactorTimePolySpace.congr ?_ _
  refine NativeCertificate.FactorTimePolySpace.comp_ofPolyTime ?_
    (fun (p : ℕ × (ComputePCtx × List ℤ)) => Nat.one_le_pow (tauEst p.2.1.1.1) 4 (by omega)) _
  refine NativeCertificate.FactorTimePolySpace.comp_polyPre
    (K₂ := fun q : (ComputePCtx × List ℤ) × (ComputePCtx × ℕ) => 4 ^ tauEst q.2.1.1.1) ?_ _
    (fun (p : ℕ × (ComputePCtx × List ℤ)) => Nat.one_le_pow (tauEst p.2.1.1.1) 4 (by omega))
  have h1 := NativeCertificate.FactorTimePolySpace.ofPolyTime
    (fst (encPair encComputePCtx (encList encIntBin)) (encPair encComputePCtx encUnary))
  have h2 := computePRootPolyCert_factorTimePolySpace.comp_polyPre
    (snd (encPair encComputePCtx (encList encIntBin)) (encPair encComputePCtx encUnary))
    (fun q => Nat.one_le_pow (tauEst q.2.1.1.1) 4 (by omega))
  exact (h1.prod h2).mono_const 2 (K' := fun q => 4 ^ tauEst q.2.1.1.1) fun q => by
    have := Nat.one_le_pow (tauEst q.2.1.1.1) 4 (by omega); omega

/-- Native certificate for `computeForestPoly`. -/
noncomputable def computeForestPolyCert :
    NativeCertificate computeForestPoly encComputePCtx (encList encIntBin) :=
  let hcnt : ComputableInPolyTime (fun ctx : ComputePCtx => (rootsList ctx.1.1).length)
      encComputePCtx encNat :=
    unary_to_binary.comp ((length_list encUnary).comp (rootsList_polyTime.comp (fst _ _).fst'))
  let hinit : ComputableInPolyTime (fun ctx : ComputePCtx => (ctx, polyOne ctx.2))
      encComputePCtx (encPair encComputePCtx (encList encIntBin)) :=
    id'.prod (polyOne_polyTime.comp (snd _ _))
  (NativeCertificate.ofPolyTime (snd _ _).snd').comp
    (IndexFold.certificate (NativeCertificate.ofPolyTime hcnt)
      (NativeCertificate.ofPolyTime hinit) forestFoldBodyCert)

/-- Prefix accumulator invariant for `computeForestPoly`. -/
private theorem forestFold_prefix_inv (ctx : ComputePCtx) :
    ∀ j, (IndexFold.run forestFoldBody j (ctx, polyOne ctx.2)).2.1 = ctx ∧
      (IndexFold.run forestFoldBody j (ctx, polyOne ctx.2)).2.2.length = dimsSize ctx.2 ∧
      PolyBoundedBits (IndexFold.run forestFoldBody j (ctx, polyOne ctx.2)).2.2
        (1 + j * (max (valBitBound ctx.1.1.graph.n) 5 + (dimsSize ctx.2).size)) := by
  intro j
  induction j with
  | zero =>
    refine ⟨rfl, length_polyOfFn _ _, ?_⟩
    simpa using polyBoundedBits_one ctx.2
  | succ j ih =>
    rcases ih with ⟨hctx, hlen, hbits⟩
    rw [IndexFold.run_succ, IndexFold.step]
    set st := IndexFold.run forestFoldBody j (ctx, polyOne ctx.2)
    have hst1 : st.2.1 = ctx := hctx
    change (forestFoldBody st).1 = ctx ∧ (forestFoldBody st).2.length = dimsSize ctx.2 ∧ _
    refine ⟨hst1, by unfold forestFoldBody; dsimp only; rw [hst1]; exact length_polyOfFn _ _, ?_⟩
    have hpr_bits : PolyBoundedBits
        (computePRootPoly (ctx, (rootsList ctx.1.1).getD st.1 0))
        (max (valBitBound ctx.1.1.graph.n) 5) := by
      unfold computePRootPoly
      set r := (rootsList ctx.1.1).getD st.1 0
      by_cases hcond : (isValidElimForestBool ctx.1.1 && decide (r < ctx.1.1.graph.n)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hef : ctx.1.1.IsValid := (isValidElimForestBool_iff _).mp hcond.1
        obtain ⟨y, hyrun, _, hyval⟩ := computePRoot_spec hef ⟨r, hcond.2⟩
        rw [hyrun, Option.getD_some]
        exact polyBoundedBits_mono hyval.2 (le_max_left _ _)
      · have hroot : computePRootNode (ctx, r) = emptyValidNode := by
          simp [computePRootNode, Bool.eq_false_iff.mpr hcond]
        have hisLeaf : computePScheme.isLeaf emptyValidNode = true :=
          computePScheme_isLeaf_of_n_eq_zero rfl
        have hfuel : 2 * 1 - 1 ≤ computePFuel (ctx, r) := by unfold computePFuel; omega
        let Inv0 : Invariant NodeX ComputePAcc (List ℤ) :=
          { node := fun x => x = emptyValidNode
            frame := fun _ _ => False
            value := fun y => y = computePScheme.leaf emptyValidNode }
        have hrun_eq : computePScheme.run computePFuel computePRootNode (ctx, r) =
            some (computePScheme.leaf emptyValidNode) := by
          refine Scheme.run_eq_some (Inv := Inv0) (H := 0) ?_ hfuel
          rw [hroot]
          exact Scheme.Eval.leaf rfl hisLeaf rfl
        rw [hrun_eq, Option.getD_some]
        have hleaf_bits : PolyBoundedBits (computePScheme.leaf emptyValidNode) 5 :=
          computePScheme_leaf_polyBoundedBits emptyValidNode
        exact polyBoundedBits_mono hleaf_bits (le_max_right _ _)
    unfold forestFoldBody
    dsimp only
    rw [hst1]
    refine polyBoundedBits_mono (polyBoundedBits_mul hbits hpr_bits) ?_
    ring_nf
    exact le_rfl

theorem computeForestPolyCert_factorTimePolySpace :
    computeForestPolyCert.FactorTimePolySpace (fun ctx => 4 ^ tauEst ctx.1.1) := by
  unfold computeForestPolyCert
  dsimp only
  let Lc (ctx : ComputePCtx) : ℕ := (encComputePCtx ctx).length + 1
  have hB : PolyBounded (fun ctx : ComputePCtx => (encComputePCtx ctx).length)
      (fun ctx => 2 * (encComputePCtx ctx).length + 1 + 40 * (Lc ctx) ^ 9 + 10) := by
    have hL : PolyBounded (fun ctx : ComputePCtx => (encComputePCtx ctx).length) Lc :=
      PolyBounded.self.add (.const 1)
    exact ((((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)).add
      ((PolyBounded.const 40).mul (hL.pow 9))).add (.const 10)
  have hcnt_poly : PolyBounded (fun ctx : ComputePCtx => (encComputePCtx ctx).length)
      (fun ctx => (rootsList ctx.1.1).length) :=
    PolyBounded.self.mono fun ctx =>
      (rootsList_length_le ctx.1.1).trans (graphN_le_encComputePCtx ctx)
  refine NativeCertificate.FactorTimePolySpace.comp_ofPolyTime ?_
    (fun _ => Nat.one_le_pow _ _ (by omega)) _
  exact IndexFold.certificate_factorTimePolySpace_of_polyBounded
    (NativeCertificate.ofPolyTime_isPolynomial _)
    (NativeCertificate.ofPolyTime_isPolynomial _)
    forestFoldBodyCert_factorTimePolySpace
    hcnt_poly
    (fun _ => Nat.one_le_pow _ _ (by omega))
    hB
    (fun ctx j _ => by
      have hctx := (forestFold_prefix_inv ctx j).1
      change 4 ^ tauEst (IndexFold.run forestFoldBody j (ctx, polyOne ctx.2)).2.1.1.1 ≤ _
      rw [hctx])
    (fun ctx j hj => by
      obtain ⟨hctx, hlen, hbits⟩ := forestFold_prefix_inv ctx j
      have hj_le : j ≤ ctx.1.1.graph.n := hj.trans (rootsList_length_le ctx.1.1)
      have hn : ctx.1.1.graph.n ≤ Lc ctx := (graphN_le_encComputePCtx ctx).trans (Nat.le_succ _)
      have hD : dimsSize ctx.2 ≤ (Lc ctx) ^ 4 := by
        refine (dimsSize_le_pow_enc ctx.2).trans (Nat.pow_le_pow_left ?_ 4)
        have := length_encPolyDims_le_encComputePCtx ctx
        dsimp only [Lc]; omega
      have hs : (dimsSize ctx.2).size ≤ (Lc ctx) ^ 4 := (Nat.size_le_self _).trans hD
      have hL1 : 1 ≤ Lc ctx := Nat.succ_pos _
      have hL_pow : ∀ a b : ℕ, a ≤ b → (Lc ctx) ^ a ≤ (Lc ctx) ^ b :=
        fun a b hab => Nat.pow_le_pow_right hL1 hab
      have hval_le : max (valBitBound ctx.1.1.graph.n) 5 + (dimsSize ctx.2).size ≤
          12 * (Lc ctx) ^ 4 := by
        have h02 : 1 ≤ (Lc ctx) ^ 2 := by simpa using hL_pow 0 2 (by omega)
        have h12 : Lc ctx ≤ (Lc ctx) ^ 2 := by simpa using hL_pow 1 2 (by omega)
        have h24 := hL_pow 2 4 (by omega)
        have h04 : 1 ≤ (Lc ctx) ^ 4 := by simpa using hL_pow 0 4 (by omega)
        have hvb : valBitBound ctx.1.1.graph.n ≤ 6 * (Lc ctx) ^ 4 :=
          valBitBound_le_pow_four hn hL1
        have hmax : max (valBitBound ctx.1.1.graph.n) 5 ≤ 6 * (Lc ctx) ^ 4 :=
          max_le hvb (by omega)
        omega
      have hBbit : 1 + j * (max (valBitBound ctx.1.1.graph.n) 5 + (dimsSize ctx.2).size) ≤
          13 * (Lc ctx) ^ 5 := by
        have hmul : j * (max (valBitBound ctx.1.1.graph.n) 5 + (dimsSize ctx.2).size) ≤
            Lc ctx * (12 * (Lc ctx) ^ 4) := Nat.mul_le_mul (hj_le.trans hn) hval_le
        have h05 : 1 ≤ (Lc ctx) ^ 5 := by simpa using hL_pow 0 5 (by omega)
        have : Lc ctx * (12 * (Lc ctx) ^ 4) = 12 * (Lc ctx) ^ 5 := by ring
        omega
      have hpEnc := length_encList_of_polyBoundedBits hlen (polyBoundedBits_mono hbits hBbit)
      have h49 := hL_pow 4 9 (by omega)
      have hpLe : (encList encIntBin
          (IndexFold.run forestFoldBody j (ctx, polyOne ctx.2)).2.2).length ≤
          40 * (Lc ctx) ^ 9 := by
        calc _ ≤ dimsSize ctx.2 * (2 * (13 * (Lc ctx) ^ 5) + 3) := hpEnc
          _ ≤ (Lc ctx) ^ 4 * (26 * (Lc ctx) ^ 5 + 3) := Nat.mul_le_mul hD (by omega)
          _ = 26 * (Lc ctx) ^ 9 + 3 * (Lc ctx) ^ 4 := by ring
          _ ≤ 40 * (Lc ctx) ^ 9 := by omega
      rw [length_encPair, hctx]
      omega)

/-- Exact semantic agreement of `computeForestPoly` with `∏_{r ∈ roots(T)} P_{(r)}(∅)`. -/
theorem computeForestPoly_polyAgrees {ctx : ComputePCtx} (hef : ctx.1.1.IsValid) :
    let ef := ctx.1.1
    let T := ef.elimForest hef
    let w : Sym2 (Fin ef.graph.n) → ℕ :=
      Sym2.lift ⟨fun a b => rawEdgeWeight ef.graph.n ctx.1.2 a.1 b.1,
        fun a b => rawEdgeWeight_comm ef.graph.n ctx.1.2 a.1 b.1⟩
    PolyAgrees ctx.2 (computeForestPoly ctx) (∏ r ∈ T.roots, polyP T w r ∅) := by
  intro ef T w
  have hprefix : ∀ j ≤ (rootsList ef).length,
      PolyAgrees ctx.2 (IndexFold.run forestFoldBody j (ctx, polyOne ctx.2)).2.2
        (((rootsList ef).take j).map fun r =>
          if hr : r < ef.graph.n then polyP T w ⟨r, hr⟩ ∅ else 1).prod := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa using polyAgrees_one ctx.2
    | succ j ih =>
      intro hj
      have hjlt : j < (rootsList ef).length := Nat.lt_of_succ_le hj
      have hctx := (forestFold_prefix_inv ctx j).1
      have hidx := IndexFold.run_index forestFoldBody j (ctx, polyOne ctx.2)
      rw [IndexFold.run_succ, IndexFold.step]
      set st := IndexFold.run forestFoldBody j (ctx, polyOne ctx.2)
      change PolyAgrees ctx.2
        (polyMul st.2.1.2 st.2.2 (computePRootPoly (st.2.1, (rootsList st.2.1.1.1).getD st.1 0))) _
      rw [hctx, hidx]
      set r := (rootsList ef)[j]'hjlt
      have hr_mem : r ∈ rootsList ef := List.getElem_mem hjlt
      have hr_lt : r < ef.graph.n := ((mem_rootsList_iff hef r).mp hr_mem).1
      have hget : (rootsList ef).getD j 0 = r := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]; rfl
      rw [hget]
      obtain ⟨y, hyrun, hyagr, _⟩ := computePRoot_spec hef ⟨r, hr_lt⟩
      have hpr : computePRootPoly (ctx, r) = y := by
        unfold computePRootPoly; rw [hyrun, Option.getD_some]
      rw [hpr, List.take_succ_eq_append_getElem hjlt, List.map_append, List.map_singleton,
        List.prod_append, List.prod_singleton]
      simp only [show (rootsList ef)[j]'hjlt < ef.graph.n from hr_lt, ↓reduceDIte]
      exact polyAgrees_mul (ih (Nat.le_of_succ_le hj)) hyagr
  have hfull := hprefix (rootsList ef).length le_rfl
  rw [List.take_length] at hfull
  have hprod_eq :
      ((rootsList ef).map fun r =>
        if hr : r < ef.graph.n then polyP T w ⟨r, hr⟩ ∅ else 1).prod =
        ∏ r ∈ T.roots, polyP T w r ∅ := by
    rw [← List.prod_toFinset _ (rootsList_nodup ef)]
    have hlt : ∀ r ∈ rootsList ef, r < ef.graph.n := fun r hr =>
      ((mem_rootsList_iff hef r).mp hr).1
    refine Finset.prod_bij
      (fun r hr => (⟨r, hlt r (List.mem_toFinset.mp hr)⟩ : Fin ef.graph.n))
      (fun r hr => ((mem_rootsList_iff hef r).mp (List.mem_toFinset.mp hr)).2)
      (fun _ _ _ _ h => congrArg Fin.val h)
      (fun r hr => ⟨r.1, List.mem_toFinset.mpr ((mem_rootsList_iff hef r.1).mpr ⟨r.isLt, hr⟩), rfl⟩)
      (fun r hr => by simp [hlt r (List.mem_toFinset.mp hr)])
  rw [hprod_eq] at hfull
  exact hfull

/-! ### Deterministic weighted consistent-matching counter and Theorem `theorem:algorithm:wdpm` -/

/-- Unary polynomial cap `C_N * (n + 1) ^ d_N` for edge weights in Theorem
`theorem:algorithm:wdpm`. -/
@[expose]
def weightCap (C_N d_N n : ℕ) : ℕ := C_N * (n + 1) ^ d_N

/-- Monotonicity of `weightCap C_N d_N` in its vertex-count argument. -/
theorem weightCap_le_of_le (C_N d_N : ℕ) {n m : ℕ} (h : n ≤ m) :
    weightCap C_N d_N n ≤ C_N * (m + 1) ^ d_N :=
  Nat.mul_le_mul_left C_N (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) d_N)

/-- `weightCap 4 2 n` dominates `1` for every `n`. -/
theorem one_le_weightCap_four_two (n : ℕ) : 1 ≤ weightCap 4 2 n := by
  unfold weightCap
  have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (Nat.succ_pos _)
  omega

/-- `weightCap 4 2 n` dominates `4 * m` whenever `m ≤ n * n`. -/
theorem four_mul_le_weightCap_four_two {n m : ℕ} (hm : m ≤ n * n) :
    4 * m ≤ weightCap 4 2 n := by
  unfold weightCap
  nlinarith

/-- Computing `weightCap C_N d_N (f x)` in unary is polynomial-time whenever `f` is. -/
theorem weightCap_polyTime {γ : Type} {encIn : γ ↪ List Bool} (C_N d_N : ℕ) {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x => weightCap C_N d_N (f x)) encIn encUnary := by
  unfold weightCap
  exact (unary_mul.comp ((const (encOut := encUnary) C_N).prod
    ((unary_pow d_N).comp (unary_add.comp (hf.prod (const (encOut := encUnary) 1)))))).of_enc_eq
      fun _ => by simp only [Function.comp_apply]

/-- Deterministic algorithm computing `|ℳ_{W, ℓ}|` for edge weights bounded by
`weightCap C_N d_N n`. -/
@[expose]
def wdpmAlgo (C_N d_N : ℕ) (x : WdpmInput) : ℕ :=
  let n := x.ef.graph.n
  let wMax := n * weightCap C_N d_N n
  if isValidElimForestBool x.ef && decide (x.targetVerts ≤ n) &&
      (x.targetVerts % 2 == 0) && decide (x.targetWeight ≤ wMax) then
    let lU := min n x.targetVerts
    let wU := min wMax x.targetWeight
    let D : PolyDims := ((lU / 2, lU / 2), (n - lU, wU))
    let p := computeForestPoly ((x.ef, x.weights), D)
    (polyCoeff D p (lU / 2) (lU / 2) (n - lU) wU).natAbs
  else 0

theorem wdpmAlgo_eq_card_consistentMatchingPairs {C_N d_N : ℕ} {x : WdpmInput}
    (hef : x.ef.IsValid)
    (hw : ∀ e ∈ x.ef.graph.graph.edgeFinset, x.edgeWeightFn e ≤ weightCap C_N d_N x.ef.graph.n) :
    wdpmAlgo C_N d_N x =
      (consistentMatchingPairs x.ef.graph.graph x.edgeWeightFn
        x.targetWeight x.targetVerts).card := by
  set n := x.ef.graph.n
  set wMax := n * weightCap C_N d_N n
  unfold wdpmAlgo
  dsimp only
  by_cases hcond :
      (isValidElimForestBool x.ef && decide (x.targetVerts ≤ n) &&
        (x.targetVerts % 2 == 0) && decide (x.targetWeight ≤ wMax)) = true
  · rw [hcond, ite_eq_left rfl]
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨_, hl_le⟩, hl_even⟩, hW_le⟩
    have hlU : min n x.targetVerts = x.targetVerts := Nat.min_eq_right hl_le
    have hwU : min wMax x.targetWeight = x.targetWeight := Nat.min_eq_right hW_le
    rw [hlU, hwU]
    set D : PolyDims :=
      ((x.targetVerts / 2, x.targetVerts / 2), (n - x.targetVerts, x.targetWeight))
    have hagr := computeForestPoly_polyAgrees (ctx := ((x.ef, x.weights), D)) hef
    have hcoeff := hagr.2 (x.targetVerts / 2) le_rfl (x.targetVerts / 2) le_rfl
      (n - x.targetVerts) le_rfl x.targetWeight le_rfl
    have heven : Even x.targetVerts := Nat.even_iff.mpr hl_even
    have hcard := coeff_prod_polyP_roots_eq_card_consistentMatchingPairs (x.ef.elimForest hef)
      x.edgeWeightFn x.targetWeight x.targetVerts heven (by simpa [Fintype.card_fin] using hl_le)
    rw [Fintype.card_fin] at hcard
    change (polyCoeff D (computeForestPoly ((x.ef, x.weights), D))
      (x.targetVerts / 2) (x.targetVerts / 2) (n - x.targetVerts) x.targetWeight).natAbs = _
    rw [hcoeff]
    change ((∏ r ∈ (x.ef.elimForest hef).roots,
      polyP (x.ef.elimForest hef) x.edgeWeightFn r ∅).coeff
      (monomialExp (x.targetVerts / 2) (x.targetVerts / 2) (n - x.targetVerts)
        x.targetWeight)).natAbs = _
    rw [hcard, Int.natAbs_natCast]
  · rw [Bool.eq_false_iff.mpr hcond, ite_eq_right Bool.false_ne_true]
    symm
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_consistentMatchingPairs] at hp
    rcases hp with ⟨hcons, hcard1, hcard2, hwt⟩
    have hvalid : isValidElimForestBool x.ef = true := (isValidElimForestBool_iff x.ef).mpr hef
    have heven : x.targetVerts % 2 = 0 := by omega
    have hle_n : x.targetVerts ≤ n := by
      have hcardV := (isMatchingEdgeSet_iff_card_edgeVerts hcons.1.1).mp hcons.1
      have hle : (edgeVerts p.1).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
      rw [Fintype.card_fin] at hle
      omega
    have hW_le : x.targetWeight ≤ wMax := by
      rw [← hwt, edgeWeight_eq_sum]
      have hsub : p.1 ∪ p.2 ⊆ x.ef.graph.graph.edgeFinset :=
        Finset.union_subset hcons.1.1 hcons.2.1.1
      have hsum : ∑ e ∈ p.1 ∪ p.2, x.edgeWeightFn e ≤
          ∑ _e ∈ p.1 ∪ p.2, weightCap C_N d_N n :=
        Finset.sum_le_sum fun e he => hw e (hsub he)
      have hcard_u : (p.1 ∪ p.2).card = x.targetVerts := by
        rw [Finset.card_union_of_disjoint hcons.2.2.1]; omega
      calc ∑ e ∈ p.1 ∪ p.2, x.edgeWeightFn e
          ≤ (p.1 ∪ p.2).card * weightCap C_N d_N n := by simpa using hsum
        _ = x.targetVerts * weightCap C_N d_N n := by rw [hcard_u]
        _ ≤ n * weightCap C_N d_N n := Nat.mul_le_mul_right _ hle_n
    apply hcond
    simp [hvalid, hle_n, heven, hW_le]

/-- Native Turing-machine certificate for `wdpmAlgo C_N d_N`. -/
noncomputable def wdpmCertificate (C_N d_N : ℕ) :
    NativeCertificate (wdpmAlgo C_N d_N) encWdpmInput encNat :=
  let hcond : ComputableInPolyTime
      (fun x : WdpmInput =>
        let n := x.ef.graph.n
        let wMax := n * weightCap C_N d_N n
        isValidElimForestBool x.ef && decide (x.targetVerts ≤ n) &&
          (x.targetVerts % 2 == 0) && decide (x.targetWeight ≤ wMax))
      encWdpmInput encBool := by
    have hef := wdpmInput_ef_polyTime
    have hW := wdpmInput_targetWeight_polyTime
    have hl := wdpmInput_targetVerts_polyTime
    have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
    have hcap : ComputableInPolyTime (fun x : WdpmInput => weightCap C_N d_N x.ef.graph.n)
        encWdpmInput encUnary := by
      unfold weightCap
      exact unary_mul.comp ((const C_N).prod
        ((unary_pow d_N).comp (unary_add.comp (hn.prod (const 1)))))
    have hwMax := unary_mul.comp (hn.prod hcap)
    have h1 := isValidElimForestBool_polyTime.comp hef
    have h2 := binary_le' hl (unary_to_binary.comp hn)
    have h3 := (binary_mod' hl (const 2)).beq (const 0)
    have h4 := binary_le' hW (unary_to_binary.comp hwMax)
    exact bool_and' (bool_and' (bool_and' h1 h2) h3) h4
  let hctx : ComputableInPolyTime
      (fun x : WdpmInput =>
        let n := x.ef.graph.n
        let wMax := n * weightCap C_N d_N n
        let lU := min n x.targetVerts
        let wU := min wMax x.targetWeight
        (((x.ef, x.weights), ((lU / 2, lU / 2), (n - lU, wU))) : ComputePCtx))
      encWdpmInput encComputePCtx := by
    have hef := wdpmInput_ef_polyTime
    have hweights := wdpmInput_weights_polyTime
    have hW := wdpmInput_targetWeight_polyTime
    have hl := wdpmInput_targetVerts_polyTime
    have hn := ugraphN_polyTime.comp (elimForestInput_graph_polyTime.comp hef)
    have hcap : ComputableInPolyTime (fun x : WdpmInput => weightCap C_N d_N x.ef.graph.n)
        encWdpmInput encUnary := by
      unfold weightCap
      exact unary_mul.comp ((const C_N).prod
        ((unary_pow d_N).comp (unary_add.comp (hn.prod (const 1)))))
    have hwMax := unary_mul.comp (hn.prod hcap)
    have hlU := binary_min_unary' hn hl
    have hwU := binary_min_unary' hwMax hW
    have hhalf : ComputableInPolyTime (fun x : WdpmInput => min x.ef.graph.n x.targetVerts / 2)
        encWdpmInput encUnary :=
      (binary_min_unary' hn (binary_div' (unary_to_binary.comp hlU) (const 2))).of_enc_eq fun x =>
        congrArg encUnary
          (Nat.min_eq_right ((Nat.div_le_self _ 2).trans (Nat.min_le_left _ _))).symm
    have hsub := unary_sub.comp (hn.prod hlU)
    exact (hef.prod hweights).prod ((hhalf.prod hhalf).prod (hsub.prod hwU))
  let hextract : ComputableInPolyTime
      (fun q : ComputePCtx × List ℤ =>
        (polyCoeff q.1.2 q.2 q.1.2.1.1 q.1.2.1.2 q.1.2.2.1 q.1.2.2.2).natAbs)
      (encPair encComputePCtx (encList encIntBin)) encNat := by
    have hD : ComputableInPolyTime (fun q : ComputePCtx × List ℤ => q.1.2)
        (encPair encComputePCtx (encList encIntBin)) encPolyDims := (fst _ _).snd'
    have hp : ComputableInPolyTime (fun q : ComputePCtx × List ℤ => q.2)
        (encPair encComputePCtx (encList encIntBin)) (encList encIntBin) := snd _ _
    exact intBin_natAbs.comp (polyCoeff_polyTime' hD hp hD.fst'.fst' hD.fst'.snd'
      hD.snd'.fst' hD.snd'.snd')
  let hyes : NativeCertificate
      (fun x : WdpmInput =>
        let n := x.ef.graph.n
        let wMax := n * weightCap C_N d_N n
        let lU := min n x.targetVerts
        let wU := min wMax x.targetWeight
        let D : PolyDims := ((lU / 2, lU / 2), (n - lU, wU))
        (polyCoeff D (computeForestPoly ((x.ef, x.weights), D))
          (lU / 2) (lU / 2) (n - lU) wU).natAbs)
      encWdpmInput encNat :=
    ((NativeCertificate.ofPolyTime hextract).comp
      ((NativeCertificate.ofPolyTime id').prod computeForestPolyCert)).comp
      (NativeCertificate.ofPolyTime hctx)
  NativeCertificate.branch (NativeCertificate.ofPolyTime hcond) hyes (NativeCertificate.const 0)

/-- **`wdpmCertificate C_N d_N` runs in time `4 ^ tauEst · poly(|input|)` and polynomial space**. -/
theorem wdpmCertificate_factorTimePolySpace (C_N d_N : ℕ) :
    (wdpmCertificate C_N d_N).FactorTimePolySpace (fun x => 4 ^ tauEst x.ef) := by
  unfold wdpmCertificate
  dsimp only
  refine NativeCertificate.FactorTimePolySpace.branch
    ((NativeCertificate.FactorTimePolySpace.ofPolyTime _).mono
      (K' := fun x : WdpmInput => 4 ^ tauEst x.ef) fun x =>
        Nat.one_le_pow (tauEst x.ef) 4 (by omega))
    ?yes (fun _ _ => le_rfl)
    ((NativeCertificate.FactorTimePolySpace.ofIsPolynomial
      (NativeCertificate.const_isPolynomial (eb := encNat) 0)).mono
      (K' := fun x : WdpmInput => 4 ^ tauEst x.ef) fun x =>
        Nat.one_le_pow (tauEst x.ef) 4 (by omega))
  refine NativeCertificate.FactorTimePolySpace.comp_polyPre
    (K₂ := fun ctx : ComputePCtx => 4 ^ tauEst ctx.1.1) ?_ _
    (fun (x : WdpmInput) => Nat.one_le_pow (tauEst x.ef) 4 (by omega))
  refine NativeCertificate.FactorTimePolySpace.comp_ofPolyTime ?_
    (fun (ctx : ComputePCtx) => Nat.one_le_pow (tauEst ctx.1.1) 4 (by omega)) _
  exact ((NativeCertificate.FactorTimePolySpace.ofPolyTime (id' (encIn := encComputePCtx))).prod
    computeForestPolyCert_factorTimePolySpace).mono_const 2
    (K' := fun ctx => 4 ^ tauEst ctx.1.1) fun ctx => by
      have := Nat.one_le_pow (tauEst ctx.1.1) 4 (by omega); omega

/-- **Theorem `theorem:algorithm:wdpm`** (`main.tex:601-604`):
For any polynomially bounded edge-weight ceiling `N_bound : ℕ → ℕ`, there is a deterministic
multi-tape Turing machine running in time `4 ^ τ · poly(|input|)` and polynomial space
`poly(|input|)` that computes `|ℳ_{W, ℓ}|` for every valid graph with elimination forest `T` of
depth `τ = tauEst x.ef = T.depth`, edge weights `≤ N_bound n`, and arbitrary `W, ℓ ∈ ℕ`. -/
theorem theorem_algorithm_wdpm {N_bound : ℕ → ℕ} (hN : Cslib.PolynomiallyBounded N_bound) :
    ∃ (e : ℕ) (f : WdpmInput → ℕ),
      ComputableInO f encWdpmInput encNat
        (fun x => 4 ^ tauEst x.ef * ((encWdpmInput x).length + 1) ^ e)
        (fun x => ((encWdpmInput x).length + 1) ^ e) ∧
      ∀ (x : WdpmInput) (hef : x.ef.IsValid),
        (∀ e ∈ x.ef.graph.graph.edgeFinset, x.edgeWeightFn e ≤ N_bound x.ef.graph.n) →
        tauEst x.ef = (x.ef.elimForest hef).depth ∧
        f x = (consistentMatchingPairs x.ef.graph.graph x.edgeWeightFn
          x.targetWeight x.targetVerts).card := by
  obtain ⟨C_N, d_N, hle⟩ := Cslib.polynomiallyBounded_iff_le.mp hN
  obtain ⟨e, hcomp⟩ := (wdpmCertificate_factorTimePolySpace C_N d_N).computableInO
  refine ⟨e, wdpmAlgo C_N d_N, hcomp, fun x hef hw => ⟨tauEst_eq_depth hef, ?_⟩⟩
  exact wdpmAlgo_eq_card_consistentMatchingPairs hef fun edge hedge =>
    (hw edge hedge).trans (hle x.ef.graph.n)

end Papers.arxiv_2603_24492

