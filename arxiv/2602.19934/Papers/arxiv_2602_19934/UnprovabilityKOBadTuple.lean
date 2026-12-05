module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.UnprovabilityKORec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-Time Bad-Tuple Scanner for Circuit Reconstruction (Section 5.1)

This module defines the `PV_1` scanner `pvFindBadTuple` locating a disagreeing 6-tuple
`encTuple6 k i n u v tag` whenever `reconstructEval c₁ c₂ k` disagrees with `evalCircuitBits`,
together with its correctness theorem `findBadTuple_spec`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM

/-- List of all encoded 6-tuples `(u, v, tag) ∈ [0, V) × [0, V) × [0, 8)` where `dBits` disagrees
with the direct-connectivity predicate `circuitCodeHasTuple n cBits`. -/
def badTuples (c₁ k n i : ℕ) (cBits dBits : List Bool) : List (List Bool) :=
  let V := n + c₁ * n ^ k
  (((List.range V).flatMap fun u =>
    (List.range V).flatMap fun v =>
    (List.range 8).map fun tag => (u, v, tag)).filter fun t =>
      evalCircuitBits dBits (encTuple6 k i n t.1 t.2.1 t.2.2) !=
        circuitCodeHasTuple n cBits t.1 t.2.1 t.2.2).map fun t =>
    encTuple6 k i n t.1 t.2.1 t.2.2

/-- First disagreeing 6-tuple bitstring in `[0, n + c₁ * n^k)^2 × [0, 8)`, or `[]` if none. -/
def findBadTuple (c₁ k n i : ℕ) (cBits dBits : List Bool) : List Bool :=
  (badTuples c₁ k n i cBits dBits).headD []

private theorem computableInPolyTime_listRange_unary :
    ComputableInPolyTime List.range encUnary (encList encNat) := by
  have hrep : ComputableInPolyTime (fun n : ℕ => List.replicate n false)
      encUnary (encList encBool) :=
    ComputableInPolyTime.replicate ComputableInPolyTime.id' (.const false)
  have hzip : ComputableInPolyTime (fun n : ℕ => (List.replicate n false).zipIdx)
      encUnary (encList (encPair encBool encUnary)) :=
    (ComputableInPolyTime.zipIdx encBool).comp hrep
  have hsnd : ComputableInPolyTime (fun q : ℕ × (Bool × ℕ) => q.2.2)
      (encPair encUnary (encPair encBool encUnary)) encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.snd encBool encUnary).comp
      (ComputableInPolyTime.snd encUnary (encPair encBool encUnary)))
  have hmap := ComputableInPolyTime.mapWith hsnd ComputableInPolyTime.id' hzip
  exact hmap.of_enc_eq fun n => by
    congr 1
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, Nat.zero_add]

theorem computableInPolyTime_findBadTuple {c₁ k : ℕ} (hk : 1 ≤ k) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => findBadTuple c₁ k p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair (encPair encUnary encNat) (encPair encBits encBits)) encBits := by
  let encIn := encPair (encPair encUnary encNat) (encPair encBits encBits)
  let encTri := encPair encNat (encPair encNat encNat)
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encNat) (encPair encBits encBits)
  have hp2 := ComputableInPolyTime.snd (encPair encUnary encNat) (encPair encBits encBits)
  have hnU : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) => p.1.1)
      encIn encUnary := ((ComputableInPolyTime.fst encUnary encNat).comp hp1).of_enc_eq fun _ => rfl
  have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) => p.1.2)
      encIn encNat := ((ComputableInPolyTime.snd encUnary encNat).comp hp1).of_enc_eq fun _ => rfl
  have hc : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) => p.2.1)
      encIn encBits := ((ComputableInPolyTime.fst encBits encBits).comp hp2).of_enc_eq fun _ => rfl
  have hd : ComputableInPolyTime (fun p : (ℕ × ℕ) × (List Bool × List Bool) => p.2.2)
      encIn encBits := ((ComputableInPolyTime.snd encBits encBits).comp hp2).of_enc_eq fun _ => rfl
  have hVU : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => p.1.1 + c₁ * p.1.1 ^ k) encIn encUnary := by
    have hc1 := ComputableInPolyTime.const (encIn := encIn) (encOut := encUnary) c₁
    exact (ComputableInPolyTime.unary_add.comp (hnU.prod
      (ComputableInPolyTime.unary_mul.comp
        (hc1.prod ((ComputableInPolyTime.unary_pow k).comp hnU))))).of_enc_eq fun _ => rfl
  have hrangeV : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) => List.range (p.1.1 + c₁ * p.1.1 ^ k))
      encIn (encList encNat) :=
    (computableInPolyTime_listRange_unary.comp hVU).of_enc_eq fun _ => rfl
  have htagList : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ =>
        (List.range 8).map fun tag => (q.1.2, q.2, tag))
      (encPair (encPair encIn encNat) encNat) (encList encTri) := by
    have hq1 := ComputableInPolyTime.fst (encPair encIn encNat) encNat
    have hu := (ComputableInPolyTime.snd encIn encNat).comp hq1
    have hv := ComputableInPolyTime.snd (encPair encIn encNat) encNat
    have hmk : ComputableInPolyTime
        (fun r : ((((ℕ × ℕ) × (List Bool × List Bool)) × ℕ) × ℕ) × ℕ => (r.1.1.2, r.1.2, r.2))
        (encPair (encPair (encPair encIn encNat) encNat) encNat) encTri :=
      ((hu.comp (ComputableInPolyTime.fst _ encNat)).prod
        ((hv.comp (ComputableInPolyTime.fst _ encNat)).prod
          (ComputableInPolyTime.snd _ encNat))).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.mapWith hmk ComputableInPolyTime.id'
      (.const (encOut := encList encNat) (List.range 8))).of_enc_eq fun _ => rfl
  have hvFlat : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × ℕ =>
        (List.range (q.1.1.1 + c₁ * q.1.1.1 ^ k)).flatMap fun v =>
          (List.range 8).map fun tag => (q.2, v, tag))
      (encPair encIn encNat) (encList encTri) :=
    (ComputableInPolyTime.flatMapWithInput
      (hrangeV.comp (ComputableInPolyTime.fst encIn encNat)) htagList).of_enc_eq fun _ => rfl
  have hallTri : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (List Bool × List Bool) =>
        (List.range (p.1.1 + c₁ * p.1.1 ^ k)).flatMap fun u =>
          (List.range (p.1.1 + c₁ * p.1.1 ^ k)).flatMap fun v =>
            (List.range 8).map fun tag => (u, v, tag))
      encIn (encList encTri) :=
    (ComputableInPolyTime.flatMapWithInput hrangeV hvFlat).of_enc_eq fun _ => rfl
  have htp := ComputableInPolyTime.fst encIn encTri
  have htt := ComputableInPolyTime.snd encIn encTri
  have htnU := hnU.comp htp
  have htnB := ComputableInPolyTime.unary_to_binary.comp htnU
  have hti := hi.comp htp
  have htc := hc.comp htp
  have htd := hd.comp htp
  have hceil := (computableInPolyTime_ceilRoot_unary (r := 2 * k) (by omega)).comp htnU
  have hfloor := (computableInPolyTime_floorRoot_unary (r := 3 * k) (by omega)).comp htnU
  have htu := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp htt
  have htvw := (ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp htt
  have htv := (ComputableInPolyTime.fst encNat encNat).comp htvw
  have httag := (ComputableInPolyTime.snd encNat encNat).comp htvw
  have hencT : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × (ℕ × ℕ × ℕ) =>
        encTuple6 k q.1.1.2 q.1.1.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair encIn encTri) encBits :=
    (computableInPolyTime_encTuple6Core.comp
      ((hceil.prod hfloor).prod ((hti.prod htnB).prod (htu.prod (htv.prod httag))))).of_enc_eq
      fun _ => rfl
  have hevalD : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × (ℕ × ℕ × ℕ) =>
        evalCircuitBits q.1.2.2 (encTuple6 k q.1.1.2 q.1.1.1 q.2.1 q.2.2.1 q.2.2.2))
      (encPair encIn encTri) encBool :=
    (computableInPolyTime_evalCircuitBits.comp (htd.prod hencT)).of_enc_eq fun _ => rfl
  have hhasT : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × (ℕ × ℕ × ℕ) =>
        circuitCodeHasTuple q.1.1.1 q.1.2.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair encIn encTri) encBool :=
    (computableInPolyTime_circuitCodeHasTuple.comp
      ((htnU.prod htc).prod (htu.prod (htv.prod httag)))).of_enc_eq fun _ => rfl
  have hneq : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (List Bool × List Bool)) × (ℕ × ℕ × ℕ) =>
        evalCircuitBits q.1.2.2 (encTuple6 k q.1.1.2 q.1.1.1 q.2.1 q.2.2.1 q.2.2.2) !=
          circuitCodeHasTuple q.1.1.1 q.1.2.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair encIn encTri) encBool :=
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.decide_eq' hevalD hhasT)).of_enc_eq fun q => by
        simp only [Function.comp_apply, encBool_apply, List.cons.injEq, and_true]
        cases evalCircuitBits q.1.2.2 (encTuple6 k q.1.1.2 q.1.1.1 q.2.1 q.2.2.1 q.2.2.2) <;>
        cases circuitCodeHasTuple q.1.1.1 q.1.2.1 q.2.1 q.2.2.1 q.2.2.2 <;> rfl
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (a : (ℕ × ℕ) × (List Bool × List Bool)) (b : ℕ × ℕ × ℕ) =>
      evalCircuitBits a.2.2 (encTuple6 k a.1.2 a.1.1 b.1 b.2.1 b.2.2) !=
        circuitCodeHasTuple a.1.1 a.2.1 b.1 b.2.1 b.2.2)
    hallTri hneq
  have hbad := ComputableInPolyTime.mapWith hencT ComputableInPolyTime.id' hfilt
  exact ((ComputableInPolyTime.headD (encA := encBits) (encL := encList encBits) []).comp
    hbad).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_pvFindBadTuple (c₁ k : ℕ) (hk : 1 ≤ k) :
    ComputableInPolyTime
      (fun v : Fin 4 → ℕ =>
        bitsToCode0 (findBadTuple c₁ k (v 0).size (v 1) (codeToBits0 (v 2)) (codeToBits0 (v 3))))
      (encFinVec encNat 4) encNat := by
  have hn : ComputableInPolyTime (fun v : Fin 4 → ℕ => (v 0).size)
      (encFinVec encNat 4) encUnary :=
    (ComputableInPolyTime.binary_size.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 4) 0 0)).of_enc_eq fun _ => rfl
  have hi : ComputableInPolyTime (fun v : Fin 4 → ℕ => v 1)
      (encFinVec encNat 4) encNat :=
    computableInPolyTime_finVec_apply (enc := encNat) (k := 4) 0 1
  have hc : ComputableInPolyTime (fun v : Fin 4 → ℕ => codeToBits0 (v 2))
      (encFinVec encNat 4) encBits :=
    (computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 4) 0 2)).of_enc_eq fun _ => rfl
  have hd : ComputableInPolyTime (fun v : Fin 4 → ℕ => codeToBits0 (v 3))
      (encFinVec encNat 4) encBits :=
    (computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 4) 0 3)).of_enc_eq fun _ => rfl
  have harg : ComputableInPolyTime
      (fun v : Fin 4 → ℕ => (((v 0).size, v 1), (codeToBits0 (v 2), codeToBits0 (v 3))))
      (encFinVec encNat 4) (encPair (encPair encUnary encNat) (encPair encBits encBits)) :=
    ((hn.prod hi).prod (hc.prod hd)).of_enc_eq fun _ => rfl
  have hraw : ComputableInPolyTime
      (fun v : Fin 4 → ℕ =>
        findBadTuple c₁ k (v 0).size (v 1) (codeToBits0 (v 2)) (codeToBits0 (v 3)))
      (encFinVec encNat 4) encBits :=
    ((computableInPolyTime_findBadTuple (c₁ := c₁) hk).comp harg).of_enc_eq fun _ => rfl
  exact (computableInPolyTime_bitsToCode0.comp hraw).of_enc_eq fun _ => rfl

/-- `PV_1` function symbol scanning for a disagreeing 6-tuple given `(u, i, cCode, dCode)`. -/
def pvFindBadTuple (c₁ k : ℕ) (hk : 1 ≤ k) : PVFunc 0 4 :=
  pvFuncOfPlain
    (fun v => bitsToCode0 (findBadTuple c₁ k (v 0).size (v 1) (codeToBits0 (v 2))
      (codeToBits0 (v 3))))
    (computableInPolyTime_pvFindBadTuple c₁ k hk)

theorem pvFindBadTuple_fn {c₁ k : ℕ} (hk : 1 ≤ k) (u i cCode dCode : ℕ) :
    (pvFindBadTuple c₁ k hk).fn ![u, i, cCode, dCode] =
      bitsToCode0 (findBadTuple c₁ k u.size i (codeToBits0 cCode) (codeToBits0 dCode)) :=
  pvFuncOfPlain_fn _ _ ![u, i, cCode, dCode]

/-- **Correctness of `findBadTuple`**: whenever `C` (size `≤ c₁ * n^k`) and `D` (size `≤ c₂ * m^k`)
disagree under `reconstructEval` on some input `x` of length `n`, `findBadTuple` returns a valid
6-tuple `encTuple6 k i n u v tag` (`u, v < n + c₁ * n^k`, `tag ≤ 7`) on which `D` disagrees with
`circuitCodeHasTuple n (encCircuit 1 ⟨n, C⟩) u v tag`. -/
theorem findBadTuple_spec {c₁ c₂ k n i : ℕ}
    (C : Circuit Boolean.signature n 1) (hC : C.size ≤ c₁ * n ^ k)
    (D : Circuit Boolean.signature (ceilRoot (2 * k) n) 1)
    (hD : D.size ≤ c₂ * (ceilRoot (2 * k) n) ^ k)
    (x : List Bool) (hx : x.length = n)
    (hi_len : (encNat i).length ≤ ceilRoot (2 * k) n)
    (hdis : reconstructEval c₁ c₂ k x (packAdvice n i (encCircuit 1 ⟨ceilRoot (2 * k) n, D⟩)) ≠
      evalCircuitBits (encCircuit 1 ⟨n, C⟩) x) :
    ∃ u < n + c₁ * n ^ k, ∃ v < n + c₁ * n ^ k, ∃ tag ≤ 7,
      findBadTuple c₁ k n i (encCircuit 1 ⟨n, C⟩) (encCircuit 1 ⟨ceilRoot (2 * k) n, D⟩) =
        encTuple6 k i n u v tag ∧
      evalCircuitBits (encCircuit 1 ⟨ceilRoot (2 * k) n, D⟩) (encTuple6 k i n u v tag) ≠
        circuitCodeHasTuple n (encCircuit 1 ⟨n, C⟩) u v tag := by
  have hex : ∃ u < n + c₁ * n ^ k, ∃ v < n + c₁ * n ^ k, ∃ tag ≤ 7,
      evalCircuitBits (encCircuit 1 ⟨ceilRoot (2 * k) n, D⟩) (encTuple6 k i n u v tag) ≠
        circuitCodeHasTuple n (encCircuit 1 ⟨n, C⟩) u v tag := by
    by_contra hall
    push Not at hall
    apply hdis
    refine reconstructEval_eq_evalCircuitBits C hC D hD x hx hi_len fun u hu v hv tag htag => ?_
    rw [hall u hu v hv tag htag, circuitCodeHasTuple_encCircuit]
  set cBits := encCircuit 1 ⟨n, C⟩
  set dBits := encCircuit 1 ⟨ceilRoot (2 * k) n, D⟩
  obtain ⟨u₀, hu₀, v₀, hv₀, tag₀, htag₀, hne₀⟩ := hex
  have hmem₀ : encTuple6 k i n u₀ v₀ tag₀ ∈ badTuples c₁ k n i cBits dBits := by
    simp only [badTuples, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range]
    refine ⟨(u₀, v₀, tag₀), ⟨⟨u₀, hu₀, v₀, hv₀, tag₀, by omega, rfl⟩, ?_⟩, rfl⟩
    cases h1 : evalCircuitBits dBits (encTuple6 k i n u₀ v₀ tag₀) <;>
    cases h2 : circuitCodeHasTuple n cBits u₀ v₀ tag₀ <;> simp_all
  have hne_list : badTuples c₁ k n i cBits dBits ≠ [] := List.ne_nil_of_mem hmem₀
  cases hbt : badTuples c₁ k n i cBits dBits with
  | nil => exact absurd hbt hne_list
  | cons z zs =>
    have hz_mem : z ∈ badTuples c₁ k n i cBits dBits := by rw [hbt]; exact List.mem_cons_self ..
    simp only [badTuples, List.mem_map, List.mem_filter, List.mem_flatMap, List.mem_range] at hz_mem
    obtain ⟨⟨u, v, tag⟩, ⟨⟨u', hu', v', hv', tag', htag', heq⟩, hbad⟩, rfl⟩ := hz_mem
    have htri : u = u' ∧ v = v' ∧ tag = tag' := by simpa [Prod.mk.injEq] using heq.symm
    obtain ⟨rfl, rfl, rfl⟩ := htri
    refine ⟨u, hu', v, hv', tag, by omega, ?_, ?_⟩
    · simp [findBadTuple, hbt]
    · intro heq'
      rw [heq'] at hbad
      cases circuitCodeHasTuple n cBits u v tag <;> simp at hbad

end Papers.arxiv_2602_19934
