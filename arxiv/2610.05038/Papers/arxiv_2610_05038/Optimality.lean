module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihao Zhou, "Optimal Oracle Complexity for
   Finite-Sum Monotone Inclusions", arXiv:2610.05038, https://arxiv.org/abs/2610.05038. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_05038.UpperBound
public import Papers.arxiv_2610_05038.LowerBound

import Mathlib.LinearAlgebra.Span.Basic

/-!
# Optimality in the Randomized Linear-Span Component-Oracle Model

Compilation of Algorithm 1 (`SwitchingRegularization`) into a genuine randomized linear-span
component-oracle algorithm on the lower-bound subclass `G = 0, u₀ = 0`, Corollary 3
(`cor:optimal`, matching `Θ(n + √n L R / ε)` worst-case expected component complexity), and a
genuine non-vacuity witness for standing Assumption 1 on a constrained non-cocoercive instance,
all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_05038.srDetAlg`, `Papers.arxiv_2610_05038.srDetAlg_isLinearSpan`,
  `Papers.arxiv_2610_05038.srDetAlg_output_eq`,
  `Papers.arxiv_2610_05038.srDetAlg_queryCount_eq`
- `Papers.arxiv_2610_05038.srRandAlg`, `Papers.arxiv_2610_05038.srRandAlg_isLinearSpan`,
  `Papers.arxiv_2610_05038.srRandAlg_expectedResidual_le`,
  `Papers.arxiv_2610_05038.srRandAlg_expectedCost_le_srCompCost`,
  `Papers.arxiv_2610_05038.srRandAlg_expectedCost_le`
- `Papers.arxiv_2610_05038.corollary_optimal_complexity`
- `Papers.arxiv_2610_05038.exists_nontrivial_mainAssumption`
-/

namespace Papers.arxiv_2610_05038

open MeasureTheory MonotoneOperator
open scoped BigOperators ENNReal RealInnerProductSpace

public section

/-! ### Regularized resolvent formula for `G = 0` -/

private theorem isMaximalMonotone_singleton_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    IsMaximalMonotone (fun _ : H ↦ ({0} : Set H)) := by
  have hG : (fun _ : H ↦ ({0} : Set H)) = ofFun (0 : H → H) := by
    ext x u; simp [ofFun_def]
  rw [hG]; exact isMaximalMonotone_zero

private theorem resolvent_regOp_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {lam τ : ℝ} (hlam : 0 ≤ lam) (hτ : 0 < τ) (b v : H) :
    resolvent (regOp (fun _ : H ↦ ({0} : Set H)) lam b) τ v =
      (1 + τ * lam)⁻¹ • (v + τ • b) := by
  have hG : IsMaximalMonotone (fun _ : H ↦ ({0} : Set H)) := isMaximalMonotone_singleton_zero
  rw [resolvent_regOp_eq hG hlam hτ b v]
  have hγ : 0 < τ / (1 + τ * lam) := div_pos hτ (by nlinarith)
  symm; rw [hG.eq_resolvent_iff hγ]
  exact ⟨0, rfl, by simp⟩

/-! ### Linear-span straight-line component-oracle traces -/

private def evalComb {d : ℕ} (k : ℕ) (w : ℕ → ℝ)
    (vs : List (EuclideanSpace ℝ (Fin d))) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin k, w j.1 • vs.reverse.getD j.1 0

private def HasSupp (k : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ j : ℕ, k ≤ j → w j = 0

private def basisVec (k : ℕ) : ℕ → ℝ :=
  fun j ↦ if j = k then 1 else 0

private theorem hasSupp_zero (k : ℕ) : HasSupp k (0 : ℕ → ℝ) := fun _ _ ↦ rfl

private theorem HasSupp.mono {k k' : ℕ} {w : ℕ → ℝ} (h : HasSupp k w) (hle : k ≤ k') :
    HasSupp k' w := fun j hj ↦ h j (hle.trans hj)

private theorem HasSupp.add {k : ℕ} {u v : ℕ → ℝ} (hu : HasSupp k u) (hv : HasSupp k v) :
    HasSupp k (u + v) := fun j hj ↦ by simp [hu j hj, hv j hj]

private theorem HasSupp.sub {k : ℕ} {u v : ℕ → ℝ} (hu : HasSupp k u) (hv : HasSupp k v) :
    HasSupp k (u - v) := fun j hj ↦ by simp [hu j hj, hv j hj]

private theorem HasSupp.smul {k : ℕ} (c : ℝ) {u : ℕ → ℝ} (hu : HasSupp k u) :
    HasSupp k (c • u) := fun j hj ↦ by simp [hu j hj]

private theorem hasSupp_basisVec (k : ℕ) : HasSupp (k + 1) (basisVec k) :=
  fun j hj ↦ by simp [basisVec, show j ≠ k by omega]

private theorem evalComb_zero {d : ℕ} (k : ℕ) (vs : List (EuclideanSpace ℝ (Fin d))) :
    evalComb k 0 vs = 0 := by simp [evalComb]

private theorem evalComb_add {d : ℕ} (k : ℕ) (u v : ℕ → ℝ)
    (vs : List (EuclideanSpace ℝ (Fin d))) :
    evalComb k (u + v) vs = evalComb k u vs + evalComb k v vs := by
  simp [evalComb, add_smul, Finset.sum_add_distrib]

private theorem evalComb_sub {d : ℕ} (k : ℕ) (u v : ℕ → ℝ)
    (vs : List (EuclideanSpace ℝ (Fin d))) :
    evalComb k (u - v) vs = evalComb k u vs - evalComb k v vs := by
  simp [evalComb, sub_smul, Finset.sum_sub_distrib]

private theorem evalComb_smul {d : ℕ} (k : ℕ) (c : ℝ) (u : ℕ → ℝ)
    (vs : List (EuclideanSpace ℝ (Fin d))) :
    evalComb k (c • u) vs = c • evalComb k u vs := by
  simp [evalComb, mul_smul, Finset.smul_sum]

private theorem evalComb_mem_span {n d : ℕ} (w : ℕ → ℝ)
    (hist : List (Fin n × EuclideanSpace ℝ (Fin d))) :
    evalComb hist.length w (hist.map Prod.snd) ∈
      Submodule.span ℝ {v | ∃ p ∈ hist, p.2 = v} := by
  unfold evalComb
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  have hj : j.1 < (hist.map Prod.snd).reverse.length := by simp [j.2]
  have hget : (hist.map Prod.snd).reverse.getD j.1 0 =
      (hist.map Prod.snd).reverse[j.1]'hj := by
    simp [List.getD_eq_getElem?_getD]
  rw [hget]
  refine Submodule.subset_span ?_
  have hmem : (hist.map Prod.snd).reverse[j.1]'hj ∈ hist.map Prod.snd := by
    rw [← List.mem_reverse]; exact List.getElem_mem hj
  rcases List.mem_map.1 hmem with ⟨p, hp, hpeq⟩
  exact ⟨p, hp, hpeq⟩

private theorem evalComb_eq_of_hasSupp {d : ℕ} {k k' : ℕ} (hle : k ≤ k') {w : ℕ → ℝ}
    (hw : HasSupp k w) {vs vs' : List (EuclideanSpace ℝ (Fin d))}
    (hvs : ∀ j < k, vs'.reverse.getD j 0 = vs.reverse.getD j 0) :
    evalComb k' w vs' = evalComb k w vs := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold evalComb
  rw [Fin.sum_univ_add]
  have htail :
      (∑ j : Fin m, w (Fin.natAdd k j).1 • vs'.reverse.getD (Fin.natAdd k j).1 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hw (k + j.1) (Nat.le_add_right k j.1)]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.val_castAdd, hvs j.1 j.2]

private abbrev LinTrace (n : ℕ) : Type := List (Fin n × (ℕ → ℝ))

private def evalHist {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    LinTrace n → List (Fin n × EuclideanSpace ℝ (Fin d))
  | [] => []
  | (idx, pt) :: prev =>
    let hist := evalHist F prev
    (idx, F idx (evalComb prev.length pt (hist.map Prod.snd))) :: hist

private theorem evalHist_length {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∀ tr : LinTrace n, (evalHist F tr).length = tr.length
  | [] => rfl
  | (_, _) :: prev => by simp [evalHist, evalHist_length F prev]

private def evalVec {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tr : LinTrace n) (w : ℕ → ℝ) : EuclideanSpace ℝ (Fin d) :=
  evalComb tr.length w ((evalHist F tr).map Prod.snd)

private theorem evalVec_zero {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (tr : LinTrace n) :
    evalVec F tr 0 = 0 := evalComb_zero _ _

private theorem evalVec_add {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tr : LinTrace n) (u v : ℕ → ℝ) :
    evalVec F tr (u + v) = evalVec F tr u + evalVec F tr v := evalComb_add _ _ _ _

private theorem evalVec_sub {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tr : LinTrace n) (u v : ℕ → ℝ) :
    evalVec F tr (u - v) = evalVec F tr u - evalVec F tr v := evalComb_sub _ _ _ _

private theorem evalVec_smul {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tr : LinTrace n) (c : ℝ) (u : ℕ → ℝ) :
    evalVec F tr (c • u) = c • evalVec F tr u := evalComb_smul _ _ _ _

private theorem evalHist_append_suffix {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ext tr : LinTrace n) :
    ∃ histExt, evalHist F (ext ++ tr) = histExt ++ evalHist F tr := by
  induction ext with
  | nil => exact ⟨[], rfl⟩
  | cons q ext' ih =>
    rcases q with ⟨idx, pt⟩
    rcases ih with ⟨histExt, h⟩
    refine ⟨(idx, F idx (evalComb (ext' ++ tr).length pt
        ((evalHist F (ext' ++ tr)).map Prod.snd))) :: histExt, ?_⟩
    simp [evalHist, h]

private theorem evalVec_append {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ext tr : LinTrace n) {w : ℕ → ℝ} (hw : HasSupp tr.length w) :
    evalVec F (ext ++ tr) w = evalVec F tr w := by
  rcases evalHist_append_suffix F ext tr with ⟨histExt, hhist⟩
  unfold evalVec
  refine evalComb_eq_of_hasSupp (by simp) hw fun j hj ↦ ?_
  rw [hhist, List.map_append, List.reverse_append]
  have hj' : j < ((evalHist F tr).map Prod.snd).reverse.length := by
    simpa [evalHist_length] using hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj']

private theorem evalVec_cons_basis {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (tr : LinTrace n) (idx : Fin n) (pt : ℕ → ℝ) :
    evalVec F ((idx, pt) :: tr) (basisVec tr.length) = F idx (evalVec F tr pt) := by
  unfold evalVec evalComb
  simp only [List.length_cons, evalHist, List.map_cons, List.reverse_cons]
  rw [Fin.sum_univ_castSucc]
  have hhead :
      (∑ j : Fin tr.length,
        basisVec tr.length j.castSucc.1 •
          (((evalHist F tr).map Prod.snd).reverse ++
            [F idx (evalComb tr.length pt ((evalHist F tr).map Prod.snd))]).getD j.castSucc.1 0) =
        0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [basisVec, Nat.ne_of_lt j.2]
  rw [hhead, zero_add]
  have hlen : ((evalHist F tr).map Prod.snd).reverse.length = tr.length := by
    simp [evalHist_length]
  simp only [Fin.val_last, basisVec, ↓reduceIte, one_smul]
  rw [List.getD_eq_getElem?_getD, ← hlen, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

private def toDetAlg {n d : ℕ} (tr : LinTrace n) (out : ℕ → ℝ) : DetComponentAlg n d where
  step hist :=
    if hlt : hist.length < tr.length then
      let q := tr.reverse[hist.length]'(by simpa using hlt)
      .query q.1 (evalComb hist.length q.2 (hist.map Prod.snd))
    else if hist.length = tr.length then
      .stop (evalComb hist.length out (hist.map Prod.snd))
    else
      .stop 0

private theorem toDetAlg_isLinearSpan {n d : ℕ} (tr : LinTrace n) (out : ℕ → ℝ) :
    (toDetAlg (d := d) tr out).IsLinearSpan := by
  rw [DetComponentAlg.isLinearSpan_iff]
  intro hist
  dsimp only [toDetAlg]
  split_ifs
  · exact evalComb_mem_span _ hist
  · exact evalComb_mem_span _ hist
  · exact Submodule.zero_mem _

private theorem drop_sub_succ_eq {α : Type*} (l : List α) {t : ℕ} (ht : t < l.length) :
    l.drop (l.length - (t + 1)) =
      l.reverse[t]'(by simpa using ht) :: l.drop (l.length - t) := by
  have hidx : l.length - (t + 1) < l.length := by omega
  have hsucc : l.length - (t + 1) + 1 = l.length - t := by omega
  rw [← hsucc, List.drop_eq_getElem_cons hidx]
  congr 1; rw [List.getElem_reverse]; congr 1; omega

private theorem toDetAlg_runState_prefix {n d : ℕ} (tr : LinTrace n) (out : ℕ → ℝ)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∀ t ≤ tr.length,
      (toDetAlg (d := d) tr out).runState F t = Sum.inl (evalHist F (tr.drop (tr.length - t)))
  | 0, _ => by rw [DetComponentAlg.runState_zero, Nat.sub_zero, List.drop_length]; rfl
  | t + 1, ht => by
    have hlt : t < tr.length := Nat.lt_of_succ_le ht
    have ih := toDetAlg_runState_prefix tr out F t (Nat.le_of_lt hlt)
    rw [DetComponentAlg.runState_succ, ih]
    dsimp only [toDetAlg]
    have hlen : (evalHist F (tr.drop (tr.length - t))).length = t := by
      rw [evalHist_length, List.length_drop]; omega
    have hlt' : (evalHist F (tr.drop (tr.length - t))).length < tr.length := by omega
    simp only [hlt', ↓reduceDIte]
    have hq : tr.reverse[(evalHist F (tr.drop (tr.length - t))).length]'(by simpa using hlt') =
        tr.reverse[t]'(by simpa using hlt) := by congr 1
    rw [drop_sub_succ_eq tr hlt, hq]
    simp only [evalHist, List.length_drop]
    have hsub : tr.length - (tr.length - t) = t := by omega
    rw [hlen, hsub]

private theorem toDetAlg_runState_stop {n d : ℕ} (tr : LinTrace n) (out : ℕ → ℝ)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (toDetAlg (d := d) tr out).runState F (tr.length + 1) =
      Sum.inr (tr.length, evalVec F tr out) := by
  have hpre := toDetAlg_runState_prefix tr out F tr.length le_rfl
  rw [Nat.sub_self, List.drop_zero] at hpre
  rw [DetComponentAlg.runState_succ, hpre]
  dsimp only [toDetAlg]
  have hlen : (evalHist F tr).length = tr.length := evalHist_length F tr
  simp only [hlen, lt_irrefl, ↓reduceDIte, ↓reduceIte]
  rfl

private theorem toDetAlg_queryCount {n d : ℕ} (tr : LinTrace n) (out : ℕ → ℝ)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (toDetAlg (d := d) tr out).queryCount F = (tr.length : ℕ∞) :=
  DetComponentAlg.queryCount_eq_of_runState_inr _ F (toDetAlg_runState_stop tr out F)

private theorem toDetAlg_output {n d : ℕ} (tr : LinTrace n) (out : ℕ → ℝ)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    (toDetAlg (d := d) tr out).output F = evalVec F tr out :=
  DetComponentAlg.output_eq_of_runState_inr _ F (toDetAlg_runState_stop tr out F)

/-! ### Trace builders for Algorithm 1 subroutines -/

private def emitMeanLoop {n : ℕ} (pt : ℕ → ℝ) :
    ∀ k : ℕ, k ≤ n → LinTrace n → LinTrace n × (ℕ → ℝ)
  | 0, _, tr => (tr, 0)
  | k + 1, hk, tr =>
    let res := emitMeanLoop pt k (by omega) tr
    ((⟨k, hk⟩, pt) :: res.1, res.2 + basisVec res.1.length)

private theorem emitMeanLoop_length {n : ℕ} (pt : ℕ → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (tr : LinTrace n),
      (emitMeanLoop pt k hk tr).1.length = tr.length + k
  | 0, _, _ => by simp [emitMeanLoop]
  | k + 1, hk, tr => by
    simp only [emitMeanLoop, List.length_cons]
    rw [emitMeanLoop_length pt k (by omega) tr]; omega

private theorem emitMeanLoop_spec {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pt : ℕ → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (tr : LinTrace n), HasSupp tr.length pt →
      let res := emitMeanLoop pt k hk tr
      (∃ ext, res.1 = ext ++ tr ∧ ext.length = k) ∧
      HasSupp res.1.length res.2 ∧
      evalVec F res.1 res.2 = ∑ j : Fin k, F ⟨j.1, by omega⟩ (evalVec F tr pt)
  | 0, _, tr, _ => ⟨⟨[], rfl, rfl⟩, hasSupp_zero _, by simp [emitMeanLoop, evalVec_zero]⟩
  | k + 1, hk, tr, hpt => by
    rcases emitMeanLoop_spec F pt k (by omega) tr hpt with ⟨⟨ext, hext, hlen⟩, hsupp, heval⟩
    set res := emitMeanLoop pt k (by omega) tr
    have hpt_eq : evalVec F res.1 pt = evalVec F tr pt := by
      rw [hext]; exact evalVec_append F ext tr hpt
    have hres_eq : evalVec F ((⟨k, hk⟩, pt) :: res.1) res.2 = evalVec F res.1 res.2 :=
      evalVec_append F [(⟨k, hk⟩, pt)] res.1 hsupp
    refine ⟨⟨(⟨k, hk⟩, pt) :: ext, by simp [emitMeanLoop, res, hext], by simp [hlen]⟩, ?_, ?_⟩
    · dsimp only [emitMeanLoop]
      exact (hsupp.mono (Nat.le_succ _)).add (hasSupp_basisVec res.1.length)
    · dsimp only [emitMeanLoop]
      rw [evalVec_add, hres_eq, evalVec_cons_basis, heval, hpt_eq, Fin.sum_univ_castSucc]
      rfl

private noncomputable def emitMeanOp {n : ℕ} (pt : ℕ → ℝ) (tr : LinTrace n) :
    LinTrace n × (ℕ → ℝ) :=
  let res := emitMeanLoop pt n le_rfl tr
  (res.1, ((n : ℝ)⁻¹) • res.2)

private theorem emitMeanOp_length {n : ℕ} (pt : ℕ → ℝ) (tr : LinTrace n) :
    (emitMeanOp pt tr).1.length = tr.length + n :=
  emitMeanLoop_length pt n le_rfl tr

private theorem emitMeanOp_spec {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pt : ℕ → ℝ) (tr : LinTrace n) (hpt : HasSupp tr.length pt) :
    let res := emitMeanOp pt tr
    (∃ ext, res.1 = ext ++ tr ∧ ext.length = n) ∧
    HasSupp res.1.length res.2 ∧
    evalVec F res.1 res.2 = meanOp F (evalVec F tr pt) := by
  rcases emitMeanLoop_spec F pt n le_rfl tr hpt with ⟨hext, hsupp, heval⟩
  refine ⟨hext, hsupp.smul _, ?_⟩
  dsimp only [emitMeanOp]; rw [evalVec_smul, heval, meanOp_apply]

private def vrEffIdx {n : ℕ} (hn : 0 < n) (i : Fin (vrEffN n)) : Fin n :=
  if h1 : n ≤ 1 then ⟨0, hn⟩
  else ⟨i.1, by
    have heq : vrEffN n = n := by
      rw [vrEffN_def]; exact ite_eq_right_iff.mpr fun h ↦ (h1 h).elim
    omega⟩

private theorem vrEffOp_eq_apply_vrEffIdx {n d : ℕ} (hn : 0 < n)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (i : Fin (vrEffN n)) (x : EuclideanSpace ℝ (Fin d)) :
    F (vrEffIdx hn i) x = vrEffOp F i x := by
  unfold vrEffIdx
  split_ifs with h1
  · exact (vrEffOp_apply_of_le_one h1 hn F i x).symm
  · exact (vrEffOp_apply_of_not_le_one h1 F i x).symm

private structure VRTraceState (n : ℕ) where
  tr : LinTrace n
  u : ℕ → ℝ
  w : ℕ → ℝ
  wPrev : ℕ → ℝ
  Fw : ℕ → ℝ

private noncomputable def emitVRStep {n : ℕ} (hn : 0 < n) (L lam : ℝ) (b : ℕ → ℝ)
    (st : VRTraceState n) (s : VRStepSample n) : VRTraceState n :=
  let p := vrProb n
  let η := vrStep n L
  let idx := vrEffIdx hn s.1
  let tr1 := (idx, st.wPrev) :: st.tr
  let FwPrev := basisVec st.tr.length
  let tr2 := (idx, st.u) :: tr1
  let Fu := basisVec tr1.length
  let uNext := (1 + η * lam)⁻¹ •
    (((1 - p) • st.u + p • st.w - η • (st.Fw - FwPrev + Fu)) + η • b)
  if s.2 then
    let ref := emitMeanOp uNext tr2
    ⟨ref.1, uNext, uNext, st.w, ref.2⟩
  else
    ⟨tr2, uNext, st.w, st.w, st.Fw⟩

private noncomputable def emitVRRun {n : ℕ} (hn : 0 < n) (L lam : ℝ) (b a : ℕ → ℝ)
    (tr : LinTrace n) : ∀ k : ℕ, FinStep (VRStepSample n) k → VRTraceState n
  | 0, _ => let init := emitMeanOp a tr; ⟨init.1, a, a, a, init.2⟩
  | k + 1, (h, s) => emitVRStep hn L lam b (emitVRRun hn L lam b a tr k h) s

private theorem emitVRRun_length {n : ℕ} (hn : 0 < n) (L lam : ℝ) (b a : ℕ → ℝ)
    (tr : LinTrace n) :
    ∀ (k : ℕ) (ω : FinStep (VRStepSample n) k),
      ((emitVRRun hn L lam b a tr k ω).tr.length : ℝ) = (tr.length : ℝ) + vrCompCostRun n k ω
  | 0, _ => by simp only [emitVRRun, vrCompCostRun_zero]; rw [emitMeanOp_length, Nat.cast_add]
  | k + 1, (h, s) => by
    simp only [emitVRRun, emitVRStep, vrCompCostRun_succ]
    split_ifs with hs
    · rw [emitMeanOp_length]; simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [emitVRRun_length hn L lam b a tr k h]
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [emitVRRun_length hn L lam b a tr k h]

private theorem emitVRRun_spec {n d : ℕ} (hn : 0 < n) {L lam : ℝ} (hL : 0 < L) (hlam : 0 ≤ lam)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b a : ℕ → ℝ) (tr : LinTrace n) (hb : HasSupp tr.length b) (ha : HasSupp tr.length a) :
    ∀ (k : ℕ) (ω : FinStep (VRStepSample n) k),
      let res := emitVRRun hn L lam b a tr k ω
      let vr := vrRun F (fun _ ↦ {0}) L lam (evalVec F tr b) (evalVec F tr a) k ω
      (∃ ext, res.tr = ext ++ tr) ∧
      HasSupp res.tr.length res.u ∧ HasSupp res.tr.length res.w ∧
      HasSupp res.tr.length res.wPrev ∧ HasSupp res.tr.length res.Fw ∧
      evalVec F res.tr res.u = vr.1 ∧ evalVec F res.tr res.w = vr.2.1 ∧
      evalVec F res.tr res.wPrev = vr.2.2 ∧
      evalVec F res.tr res.Fw = meanOp F vr.2.1
  | 0, ω => by
    rcases emitMeanOp_spec F a tr ha with ⟨⟨ext, hext, _⟩, hFw_s, hFw_e⟩
    have ha1 : HasSupp (emitMeanOp a tr).1.length a :=
      ha.mono (by rw [hext, List.length_append]; omega)
    have ha_e : evalVec F (emitMeanOp a tr).1 a = evalVec F tr a := by
      rw [hext]; exact evalVec_append F ext tr ha
    dsimp only [emitVRRun]
    rw [vrRun_zero]
    exact ⟨⟨ext, hext⟩, ha1, ha1, ha1, hFw_s, ha_e, ha_e, ha_e, hFw_e⟩
  | k + 1, (h, s) => by
    rcases emitVRRun_spec hn hL hlam F b a tr hb ha k h with
      ⟨⟨ext, hext⟩, hu_s, hw_s, hwp_s, hFw_s, hu_e, hw_e, hwp_e, hFw_e⟩
    set st := emitVRRun hn L lam b a tr k h
    set vr := vrRun F (fun _ ↦ {0}) L lam (evalVec F tr b) (evalVec F tr a) k h
    set p := vrProb n
    set η := vrStep n L
    set idx := vrEffIdx hn s.1
    set tr1 := (idx, st.wPrev) :: st.tr
    set FwPrev := basisVec st.tr.length
    set tr2 := (idx, st.u) :: tr1
    set Fu := basisVec tr1.length
    set uNext := (1 + η * lam)⁻¹ •
      (((1 - p) • st.u + p • st.w - η • (st.Fw - FwPrev + Fu)) + η • b)
    have hb_st : HasSupp st.tr.length b := hb.mono (by rw [hext, List.length_append]; omega)
    have hb_e : evalVec F st.tr b = evalVec F tr b := by
      rw [hext]; exact evalVec_append F ext tr hb
    have htr2_eq : tr2 = [(idx, st.u), (idx, st.wPrev)] ++ st.tr := rfl
    have hlen_le2 : st.tr.length ≤ tr2.length := by simp [tr2, tr1]; omega
    have hu_s2 : HasSupp tr2.length st.u := hu_s.mono hlen_le2
    have hw_s2 : HasSupp tr2.length st.w := hw_s.mono hlen_le2
    have hFw_s2 : HasSupp tr2.length st.Fw := hFw_s.mono hlen_le2
    have hb_s2 : HasSupp tr2.length b := hb_st.mono hlen_le2
    have hFwPrev_s1 : HasSupp tr1.length FwPrev := hasSupp_basisVec st.tr.length
    have hFwPrev_s2 : HasSupp tr2.length FwPrev := hFwPrev_s1.mono (Nat.le_succ _)
    have hFu_s2 : HasSupp tr2.length Fu := hasSupp_basisVec tr1.length
    have huNext_s2 : HasSupp tr2.length uNext :=
      ((((hu_s2.smul _).add (hw_s2.smul _)).sub
        (((hFw_s2.sub hFwPrev_s2).add hFu_s2).smul _)).add (hb_s2.smul _)).smul _
    have hu_e1 : evalVec F tr1 st.u = vr.1 := by
      rw [show tr1 = [(idx, st.wPrev)] ++ st.tr from rfl, evalVec_append F _ _ hu_s, hu_e]
    have hu_e2 : evalVec F tr2 st.u = vr.1 := by
      rw [htr2_eq, evalVec_append F _ _ hu_s, hu_e]
    have hw_e2 : evalVec F tr2 st.w = vr.2.1 := by
      rw [htr2_eq, evalVec_append F _ _ hw_s, hw_e]
    have hFw_e2 : evalVec F tr2 st.Fw = meanOp F vr.2.1 := by
      rw [htr2_eq, evalVec_append F _ _ hFw_s, hFw_e]
    have hb_e2 : evalVec F tr2 b = evalVec F tr b := by
      rw [htr2_eq, evalVec_append F _ _ hb_st, hb_e]
    have hFwPrev_e2 : evalVec F tr2 FwPrev = vrEffOp F s.1 vr.2.2 := by
      rw [show tr2 = [(idx, st.u)] ++ tr1 from rfl, evalVec_append F _ _ hFwPrev_s1,
        evalVec_cons_basis, hwp_e, vrEffOp_eq_apply_vrEffIdx hn F s.1]
    have hFu_e2 : evalVec F tr2 Fu = vrEffOp F s.1 vr.1 := by
      rw [evalVec_cons_basis, hu_e1, vrEffOp_eq_apply_vrEffIdx hn F s.1]
    have huNext_e2 : evalVec F tr2 uNext =
        (vrStepUpdate F (fun _ ↦ {0}) L lam (evalVec F tr b) vr s).1 := by
      rw [vrStepUpdate_def]; dsimp only
      rw [resolvent_regOp_zero hlam (vrStep_pos hL), meanOp_vrEffOp hn]
      simp only [uNext, evalVec_smul, evalVec_add, evalVec_sub, hu_e2, hw_e2, hFw_e2,
        hFwPrev_e2, hFu_e2, hb_e2, p, η]
    dsimp only [emitVRRun, emitVRStep]
    rw [vrRun_succ]
    by_cases hs : s.2
    · rcases emitMeanOp_spec F uNext tr2 huNext_s2 with ⟨⟨extR, hextR, _⟩, hFwR_s, hFwR_e⟩
      have hlen_leR : tr2.length ≤ (emitMeanOp uNext tr2).1.length := by
        rw [hextR, List.length_append]; omega
      have huNext_eR : evalVec F (emitMeanOp uNext tr2).1 uNext =
          (vrStepUpdate F (fun _ ↦ {0}) L lam (evalVec F tr b) vr s).1 := by
        rw [hextR, evalVec_append F extR tr2 huNext_s2, huNext_e2]
      have hw_eR : evalVec F (emitMeanOp uNext tr2).1 st.w = vr.2.1 := by
        rw [hextR, evalVec_append F extR tr2 hw_s2, hw_e2]
      simp only [hs, ↓reduceIte]
      refine ⟨⟨extR ++ [(idx, st.u), (idx, st.wPrev)] ++ ext, ?_⟩,
        huNext_s2.mono hlen_leR, huNext_s2.mono hlen_leR, hw_s2.mono hlen_leR, hFwR_s,
        huNext_eR, ?_, ?_, ?_⟩
      · change (emitMeanOp uNext tr2).1 = _; rw [hextR, htr2_eq, hext]; simp
      · rw [vrStepUpdate_def]; dsimp only; simp only [hs, ↓reduceIte]
        rw [vrStepUpdate_def] at huNext_eR; exact huNext_eR
      · rw [vrStepUpdate_def]; exact hw_eR
      · rw [vrStepUpdate_def]; dsimp only; simp only [hs, ↓reduceIte]
        rw [hFwR_e, huNext_e2, vrStepUpdate_def]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨[(idx, st.u), (idx, st.wPrev)] ++ ext, ?_⟩,
        huNext_s2, hw_s2, hw_s2, hFw_s2, huNext_e2, ?_, ?_, ?_⟩
      · change tr2 = _; rw [htr2_eq, hext]; simp
      · rw [vrStepUpdate_def]; dsimp only; simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact hw_e2
      · rw [vrStepUpdate_def]; exact hw_e2
      · rw [vrStepUpdate_def]; dsimp only; simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact hFw_e2

private noncomputable def emitCenteredIter {n : ℕ} (L lam : ℝ) (b a v : ℕ → ℝ) (tr : LinTrace n) :
    ∀ k : ℕ, FinStep (Fin n) k → LinTrace n × (ℕ → ℝ)
  | 0, _ => (tr, a)
  | k + 1, (hist, i) =>
    let res := emitCenteredIter L lam b a v tr k hist
    let τ := centeredTau L lam
    let tr1 := (i, res.2) :: res.1
    let Fw := basisVec res.1.length
    let tr2 := (i, a) :: tr1
    let Fa := basisVec tr1.length
    let wNext := (1 + τ * lam)⁻¹ • ((res.2 - τ • (v + Fw - Fa)) + τ • b)
    (tr2, wNext)

private theorem emitCenteredIter_length {n : ℕ} (L lam : ℝ) (b a v : ℕ → ℝ) (tr : LinTrace n) :
    ∀ (k : ℕ) (ω : FinStep (Fin n) k),
      (emitCenteredIter L lam b a v tr k ω).1.length = tr.length + 2 * k
  | 0, _ => by simp [emitCenteredIter]
  | k + 1, (h, _) => by
    simp only [emitCenteredIter, List.length_cons]
    rw [emitCenteredIter_length L lam b a v tr k h]; omega

private theorem emitCenteredIter_spec {n d : ℕ} {L lam : ℝ} (hlam : 0 < lam)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b a v : ℕ → ℝ) (tr : LinTrace n)
    (hb : HasSupp tr.length b) (ha : HasSupp tr.length a) (hv : HasSupp tr.length v) :
    ∀ (k : ℕ) (ω : FinStep (Fin n) k),
      let res := emitCenteredIter L lam b a v tr k ω
      (∃ ext, res.1 = ext ++ tr) ∧ HasSupp res.1.length res.2 ∧
      evalVec F res.1 res.2 =
        centeredIter F (fun _ ↦ {0}) L lam (evalVec F tr b) (evalVec F tr a) (evalVec F tr v) k ω
  | 0, _ => ⟨⟨[], rfl⟩, ha, by rw [centeredIter_zero]; rfl⟩
  | k + 1, (hist, i) => by
    rcases emitCenteredIter_spec hlam F b a v tr hb ha hv k hist with ⟨⟨ext, hext⟩, hw_s, hw_e⟩
    set res := emitCenteredIter L lam b a v tr k hist
    set τ := centeredTau L lam
    set tr1 := (i, res.2) :: res.1
    set Fw := basisVec res.1.length
    set tr2 := (i, a) :: tr1
    set Fa := basisVec tr1.length
    set wNext := (1 + τ * lam)⁻¹ • ((res.2 - τ • (v + Fw - Fa)) + τ • b)
    have htr2_eq : tr2 = [(i, a), (i, res.2)] ++ res.1 := rfl
    have hlen_le1 : tr.length ≤ res.1.length := by rw [hext, List.length_append]; omega
    have hlen_le2 : res.1.length ≤ tr2.length := by simp [tr2, tr1]; omega
    have hb_s1 : HasSupp res.1.length b := hb.mono hlen_le1
    have ha_s1 : HasSupp res.1.length a := ha.mono hlen_le1
    have hv_s1 : HasSupp res.1.length v := hv.mono hlen_le1
    have hFw_s1 : HasSupp tr1.length Fw := hasSupp_basisVec res.1.length
    have hwNext_s : HasSupp tr2.length wNext :=
      (((hw_s.mono hlen_le2).sub
        ((((hv_s1.mono hlen_le2).add (hFw_s1.mono (Nat.le_succ _))).sub
          (hasSupp_basisVec tr1.length)).smul _)).add
        ((hb_s1.mono hlen_le2).smul _)).smul _
    refine ⟨⟨[(i, a), (i, res.2)] ++ ext, ?_⟩, hwNext_s, ?_⟩
    · change tr2 = _; rw [htr2_eq, hext]; simp
    · have ha_e1 : evalVec F tr1 a = evalVec F tr a := by
        rw [show tr1 = [(i, res.2)] ++ res.1 from rfl, evalVec_append F _ _ ha_s1,
          hext, evalVec_append F ext tr ha]
      have hw_e2 : evalVec F tr2 res.2 = evalVec F res.1 res.2 := by
        rw [htr2_eq, evalVec_append F _ _ hw_s]
      have hv_e2 : evalVec F tr2 v = evalVec F tr v := by
        rw [htr2_eq, evalVec_append F _ _ hv_s1, hext, evalVec_append F ext tr hv]
      have hb_e2 : evalVec F tr2 b = evalVec F tr b := by
        rw [htr2_eq, evalVec_append F _ _ hb_s1, hext, evalVec_append F ext tr hb]
      have hFw_e2 : evalVec F tr2 Fw = F i (evalVec F res.1 res.2) := by
        rw [show tr2 = [(i, a)] ++ tr1 from rfl, evalVec_append F _ _ hFw_s1, evalVec_cons_basis]
      have hFa_e2 : evalVec F tr2 Fa = F i (evalVec F tr a) := by
        rw [evalVec_cons_basis, ha_e1]
      change evalVec F tr2 wNext = _
      rw [centeredIter_succ, resolvent_regOp_zero hlam.le (centeredTau_pos hlam)]
      simp only [wNext, evalVec_smul, evalVec_add, evalVec_sub, hw_e2, hv_e2, hb_e2,
        hFw_e2, hFa_e2, hw_e, τ]

private def emitBatchDiff {n : ℕ} (x xNext : ℕ → ℝ) (tr : LinTrace n) :
    ∀ k : ℕ, FinStep (Fin n) k → LinTrace n × (ℕ → ℝ)
  | 0, _ => (tr, 0)
  | k + 1, (h, i) =>
    let res := emitBatchDiff x xNext tr k h
    let tr1 := (i, xNext) :: res.1
    let FxNext := basisVec res.1.length
    let tr2 := (i, x) :: tr1
    let Fx := basisVec tr1.length
    (tr2, res.2 + (FxNext - Fx))

private theorem emitBatchDiff_length {n : ℕ} (x xNext : ℕ → ℝ) (tr : LinTrace n) :
    ∀ (k : ℕ) (ω : FinStep (Fin n) k),
      (emitBatchDiff x xNext tr k ω).1.length = tr.length + 2 * k
  | 0, _ => by simp [emitBatchDiff]
  | k + 1, (h, _) => by
    simp only [emitBatchDiff, List.length_cons]
    rw [emitBatchDiff_length x xNext tr k h]; omega

private theorem emitBatchDiff_spec {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x xNext : ℕ → ℝ) (tr : LinTrace n)
    (hx : HasSupp tr.length x) (hxNext : HasSupp tr.length xNext) :
    ∀ (k : ℕ) (batch : FinStep (Fin n) k),
      let res := emitBatchDiff x xNext tr k batch
      (∃ ext, res.1 = ext ++ tr) ∧ HasSupp res.1.length res.2 ∧
      evalVec F res.1 res.2 =
        batchSum (fun i ↦ F i (evalVec F tr xNext) - F i (evalVec F tr x)) k batch
  | 0, _ => ⟨⟨[], rfl⟩, hasSupp_zero _, by simp [emitBatchDiff, evalVec_zero]⟩
  | k + 1, (h, i) => by
    rcases emitBatchDiff_spec F x xNext tr hx hxNext k h with ⟨⟨ext, hext⟩, hs_s, hs_e⟩
    set res := emitBatchDiff x xNext tr k h
    set tr1 := (i, xNext) :: res.1
    set FxNext := basisVec res.1.length
    set tr2 := (i, x) :: tr1
    set Fx := basisVec tr1.length
    have htr2_eq : tr2 = [(i, x), (i, xNext)] ++ res.1 := rfl
    have hlen_le1 : tr.length ≤ res.1.length := by rw [hext, List.length_append]; omega
    have hlen_le2 : res.1.length ≤ tr2.length := by simp [tr2, tr1]; omega
    have hx_s1 : HasSupp res.1.length x := hx.mono hlen_le1
    have hFxNext_s1 : HasSupp tr1.length FxNext := hasSupp_basisVec res.1.length
    refine ⟨⟨[(i, x), (i, xNext)] ++ ext, ?_⟩, ?_, ?_⟩
    · change tr2 = _; rw [htr2_eq, hext]; simp
    · exact (hs_s.mono hlen_le2).add
        ((hFxNext_s1.mono (Nat.le_succ _)).sub (hasSupp_basisVec tr1.length))
    · change evalVec F tr2 (res.2 + (FxNext - Fx)) = _
      have hs_e2 : evalVec F tr2 res.2 = evalVec F res.1 res.2 := by
        rw [htr2_eq, evalVec_append F _ _ hs_s]
      have hxNext_e1 : evalVec F res.1 xNext = evalVec F tr xNext := by
        rw [hext, evalVec_append F ext tr hxNext]
      have hx_e1 : evalVec F tr1 x = evalVec F tr x := by
        rw [show tr1 = [(i, xNext)] ++ res.1 from rfl, evalVec_append F _ _ hx_s1,
          hext, evalVec_append F ext tr hx]
      have hFxNext_e2 : evalVec F tr2 FxNext = F i (evalVec F tr xNext) := by
        rw [show tr2 = [(i, x)] ++ tr1 from rfl, evalVec_append F _ _ hFxNext_s1,
          evalVec_cons_basis, hxNext_e1]
      have hFx_e2 : evalVec F tr2 Fx = F i (evalVec F tr x) := by
        rw [evalVec_cons_basis, hx_e1]
      rw [evalVec_add, evalVec_sub, hs_e2, hs_e, hFxNext_e2, hFx_e2, batchSum_succ]

private structure SRTraceState (n : ℕ) where
  tr : LinTrace n
  x : ℕ → ℝ
  b : ℕ → ℝ
  v : ℕ → ℝ

private noncomputable def emitSRStep {n : ℕ} (hn : 0 < n) (L R eps : ℝ) (s : ℕ)
    (st : SRTraceState n) (samp : StageSample n L R eps s) : SRTraceState n :=
  let lam := stageLam R eps s
  if s < switchStage n L R eps then
    let vr := emitVRRun hn L lam st.b st.x st.tr (vrSteps n L lam) samp.1
    let bNext := if s < totalStages L R eps then st.b + lam • vr.u else st.b
    ⟨vr.tr, vr.u, bNext, 0⟩
  else
    let initV : LinTrace n × (ℕ → ℝ) :=
      if s = switchStage n L R eps then emitMeanOp st.x st.tr else (st.tr, st.v)
    let cen := emitCenteredIter L lam st.b st.x initV.2 initV.1 (centeredSteps L lam) samp.2.1
    if s < totalStages L R eps then
      let bNext := st.b + lam • cen.2
      let trk := emitBatchDiff st.x cen.2 cen.1 (trackBatchSize L lam) samp.2.2
      let vNext := initV.2 + ((trackBatchSize L lam : ℝ)⁻¹) • trk.2
      ⟨trk.1, cen.2, bNext, vNext⟩
    else
      ⟨cen.1, cen.2, st.b, initV.2⟩

private noncomputable def emitSRRun {n : ℕ} (hn : 0 < n) (L R eps : ℝ) :
    ∀ s : ℕ, StageHist n L R eps s → SRTraceState n
  | 0, _ => ⟨[], 0, 0, 0⟩
  | s + 1, (ω, samp) => emitSRStep hn L R eps s (emitSRRun hn L R eps s ω) samp

private theorem emitSRStep_length {n : ℕ} (hn : 0 < n) (L R eps : ℝ) (s : ℕ)
    (st : SRTraceState n) (samp : StageSample n L R eps s) :
    ((emitSRStep hn L R eps s st samp).tr.length : ℝ) =
      (st.tr.length : ℝ) + srStageCompCost n L R eps s samp := by
  rw [srStageCompCost_def]
  dsimp only [emitSRStep]
  by_cases hK : s < switchStage n L R eps
  · simp only [hK, ↓reduceIte, vrCompCost_apply]
    exact emitVRRun_length hn L (stageLam R eps s) st.b st.x st.tr _ samp.1
  · simp only [hK, ↓reduceIte, centeredCompCost_def]
    by_cases hS : s < totalStages L R eps
    · simp only [hS, ↓reduceIte]
      by_cases hEq : s = switchStage n L R eps
      · simp only [hEq, ↓reduceIte]
        rw [emitBatchDiff_length, emitCenteredIter_length, emitMeanOp_length, hEq]
        push_cast; ring
      · simp only [hEq, ↓reduceIte]
        rw [emitBatchDiff_length, emitCenteredIter_length]
        push_cast; ring
    · simp only [hS, ↓reduceIte]
      by_cases hEq : s = switchStage n L R eps
      · simp only [hEq, ↓reduceIte]
        rw [emitCenteredIter_length, emitMeanOp_length, hEq]
        push_cast; ring
      · simp only [hEq, ↓reduceIte]
        rw [emitCenteredIter_length]
        push_cast; ring

private theorem emitSRRun_length_eq_sum {n : ℕ} (hn : 0 < n) (L R eps : ℝ) :
    ∀ (t : ℕ) (ω : StageHist n L R eps t),
      ((emitSRRun hn L R eps t ω).tr.length : ℝ) =
        ∑ s : Fin t, srStageCompCost n L R eps s.1 (stageProj (Nat.succ_le_of_lt s.2) ω).2
  | 0, _ => by simp [emitSRRun]
  | t + 1, (ω, samp) => by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hhead :
        (∑ s : Fin t,
          srStageCompCost n L R eps s.1
            (stageProj (Nat.succ_le_of_lt s.castSucc.2) (ω, samp)).2) =
          ∑ s : Fin t,
            srStageCompCost n L R eps s.1 (stageProj (Nat.succ_le_of_lt s.2) ω).2 := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hproj : stageProj (Nat.succ_le_of_lt s.castSucc.2) (ω, samp) =
          stageProj (Nat.succ_le_of_lt s.2) ω :=
        stageProj_succ (Nat.succ_le_of_lt s.2) (ω, samp)
      rw [hproj]
    have hlast : (stageProj (Nat.succ_le_of_lt (Fin.last t).2) (ω, samp)).2 = samp := by
      let ω' : StageHist n L R eps (t + 1) := (ω, samp)
      change (stageProj (le_refl (t + 1)) ω').2 = samp
      rw [stageProj_refl]
    rw [hhead, hlast, ← emitSRRun_length_eq_sum hn L R eps t ω]
    exact emitSRStep_length hn L R eps t (emitSRRun hn L R eps t ω) samp

private theorem integral_emitSRRun_length {n : ℕ} (hn : 0 < n) (L R eps : ℝ) :
    ∀ t : ℕ,
      ∫ ω, ((emitSRRun hn L R eps t ω).tr.length : ℝ) ∂stageHistMeasure n L R eps t =
        ∑ s ∈ Finset.range t,
          ∫ samp, srStageCompCost n L R eps s samp ∂stageMeasure n L R eps s
  | 0 => by rw [integral_stageHistMeasure_zero]; simp [emitSRRun]
  | t + 1 => by
    have := isProbabilityMeasure_stageHistMeasure hn L R eps t
    have := isProbabilityMeasure_stageMeasure hn L R eps t
    rw [integral_stageHistMeasure_succ hn t]
    have hinner : ∀ ω : StageHist n L R eps t,
        ∫ samp, ((emitSRRun hn L R eps (t + 1) (ω, samp)).tr.length : ℝ)
            ∂stageMeasure n L R eps t =
          ((emitSRRun hn L R eps t ω).tr.length : ℝ) +
            ∫ samp, srStageCompCost n L R eps t samp ∂stageMeasure n L R eps t := by
      intro ω
      simp_rw [emitSRRun, emitSRStep_length]
      rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    simp_rw [hinner]
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_emitSRRun_length hn L R eps t, Finset.sum_range_succ]

private theorem emitSRRun_spec {n d : ℕ} (hn : 0 < n) {L R eps : ℝ}
    (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    ∀ (s : ℕ) (ω : StageHist n L R eps s),
      let res := emitSRRun hn L R eps s ω
      let st := srRun F (fun _ ↦ {0}) L R eps 0 s ω
      HasSupp res.tr.length res.x ∧ HasSupp res.tr.length res.b ∧
      HasSupp res.tr.length res.v ∧
      evalVec F res.tr res.x = st.x ∧ evalVec F res.tr res.b = st.b ∧
      (switchStage n L R eps < s → evalVec F res.tr res.v = st.v)
  | 0, _ => ⟨hasSupp_zero _, hasSupp_zero _, hasSupp_zero _,
      by simp [emitSRRun, evalVec_zero], by simp [emitSRRun, evalVec_zero], fun h ↦ by omega⟩
  | s + 1, (ω, samp) => by
    rcases emitSRRun_spec hn hL hR heps F s ω with
      ⟨hx_s, hb_s, hv_s, hx_e, hb_e, hv_e⟩
    set res := emitSRRun hn L R eps s ω
    set st := srRun F (fun _ ↦ {0}) L R eps 0 s ω
    set lam := stageLam R eps s
    have hlam : 0 < lam := stageLam_pos hR heps s
    rw [srRun_succ, srStep_def]
    dsimp only [emitSRRun, emitSRStep]
    by_cases hK : s < switchStage n L R eps
    · simp only [hK, ↓reduceIte]
      rcases emitVRRun_spec hn hL hlam.le F res.b res.x res.tr hb_s hx_s
          (vrSteps n L lam) samp.1 with ⟨⟨ext, hext⟩, hu_s, _, _, _, hu_e, _, _, _⟩
      set vr := emitVRRun hn L lam res.b res.x res.tr (vrSteps n L lam) samp.1
      have hlen_le : res.tr.length ≤ vr.tr.length := by rw [hext, List.length_append]; omega
      have hb_e' : evalVec F vr.tr res.b = st.b := by
        rw [hext, evalVec_append F ext res.tr hb_s, hb_e]
      have hxNext_e : evalVec F vr.tr vr.u =
          vrContract F (fun _ ↦ {0}) L lam st.b st.x samp.1 := by
        rw [vrContract_apply, ← hb_e, ← hx_e]; exact hu_e
      refine ⟨hu_s, ?_, hasSupp_zero _, hxNext_e, ?_, fun hlt ↦ by omega⟩
      · split_ifs
        · exact (hb_s.mono hlen_le).add (hu_s.smul _)
        · exact hb_s.mono hlen_le
      · split_ifs
        · rw [evalVec_add, evalVec_smul, hb_e', hxNext_e]
        · exact hb_e'
    · simp only [hK, ↓reduceIte]
      have hinit :
          let initV : LinTrace n × (ℕ → ℝ) :=
            if s = switchStage n L R eps then emitMeanOp res.x res.tr else (res.tr, res.v)
          (∃ ext0, initV.1 = ext0 ++ res.tr) ∧ HasSupp initV.1.length initV.2 ∧
          evalVec F initV.1 initV.2 =
            (if s = switchStage n L R eps then meanOp F st.x else st.v) := by
        dsimp only
        by_cases hEq : s = switchStage n L R eps
        · simp only [hEq, ↓reduceIte]
          rcases emitMeanOp_spec F res.x res.tr hx_s with ⟨⟨ext0, hext0, _⟩, hv0_s, hv0_e⟩
          exact ⟨⟨ext0, hext0⟩, hv0_s, by rw [hv0_e, hx_e]⟩
        · simp only [hEq, ↓reduceIte]
          exact ⟨⟨[], rfl⟩, hv_s, hv_e (by omega)⟩
      rcases hinit with ⟨⟨ext0, hext0⟩, hv0_s, hv0_e⟩
      set initV : LinTrace n × (ℕ → ℝ) :=
        if s = switchStage n L R eps then emitMeanOp res.x res.tr else (res.tr, res.v)
      have hlen0 : res.tr.length ≤ initV.1.length := by rw [hext0, List.length_append]; omega
      have hx_s0 : HasSupp initV.1.length res.x := hx_s.mono hlen0
      have hb_s0 : HasSupp initV.1.length res.b := hb_s.mono hlen0
      have hx_e0 : evalVec F initV.1 res.x = st.x := by
        rw [hext0, evalVec_append F ext0 res.tr hx_s, hx_e]
      have hb_e0 : evalVec F initV.1 res.b = st.b := by
        rw [hext0, evalVec_append F ext0 res.tr hb_s, hb_e]
      rcases emitCenteredIter_spec hlam F res.b res.x initV.2 initV.1 hb_s0 hx_s0 hv0_s
          (centeredSteps L lam) samp.2.1 with ⟨⟨extC, hextC⟩, hcen_s, hcen_e⟩
      set cen := emitCenteredIter L lam res.b res.x initV.2 initV.1 (centeredSteps L lam) samp.2.1
      have hlenC : initV.1.length ≤ cen.1.length := by rw [hextC, List.length_append]; omega
      have hx_sC : HasSupp cen.1.length res.x := hx_s0.mono hlenC
      have hb_sC : HasSupp cen.1.length res.b := hb_s0.mono hlenC
      have hv0_sC : HasSupp cen.1.length initV.2 := hv0_s.mono hlenC
      have hx_eC : evalVec F cen.1 res.x = st.x := by
        rw [hextC, evalVec_append F extC initV.1 hx_s0, hx_e0]
      have hb_eC : evalVec F cen.1 res.b = st.b := by
        rw [hextC, evalVec_append F extC initV.1 hb_s0, hb_e0]
      have hv0_eC : evalVec F cen.1 initV.2 =
          (if s = switchStage n L R eps then meanOp F st.x else st.v) := by
        rw [hextC, evalVec_append F extC initV.1 hv0_s, hv0_e]
      have hcen_e' : evalVec F cen.1 cen.2 =
          centeredContract F (fun _ ↦ {0}) L lam st.b st.x
            (if s = switchStage n L R eps then meanOp F st.x else st.v) samp.2.1 := by
        rw [centeredContract_def, ← hv0_e, ← hb_e0, ← hx_e0]; exact hcen_e
      by_cases hS : s < totalStages L R eps
      · simp only [hS, ↓reduceIte]
        rcases emitBatchDiff_spec F res.x cen.2 cen.1 hx_sC hcen_s
            (trackBatchSize L lam) samp.2.2 with ⟨⟨extT, hextT⟩, htrk_s, htrk_e⟩
        set trk := emitBatchDiff res.x cen.2 cen.1 (trackBatchSize L lam) samp.2.2
        have hlenT : cen.1.length ≤ trk.1.length := by rw [hextT, List.length_append]; omega
        have hcen_eT : evalVec F trk.1 cen.2 =
            centeredContract F (fun _ ↦ {0}) L lam st.b st.x
              (if s = switchStage n L R eps then meanOp F st.x else st.v) samp.2.1 := by
          rw [hextT, evalVec_append F extT cen.1 hcen_s, hcen_e']
        have hb_eT : evalVec F trk.1 res.b = st.b := by
          rw [hextT, evalVec_append F extT cen.1 hb_sC, hb_eC]
        have hv0_eT : evalVec F trk.1 initV.2 =
            (if s = switchStage n L R eps then meanOp F st.x else st.v) := by
          rw [hextT, evalVec_append F extT cen.1 hv0_sC, hv0_eC]
        refine ⟨hcen_s.mono hlenT, (hb_sC.mono hlenT).add ((hcen_s.mono hlenT).smul _),
          (hv0_sC.mono hlenT).add (htrk_s.smul _), hcen_eT, ?_, fun _ ↦ ?_⟩
        · rw [evalVec_add, evalVec_smul, hb_eT, hcen_eT]
        · rw [evalVec_add, evalVec_smul, hv0_eT, htrk_e, hx_eC, hcen_e', trackUpdate_def]
      · simp only [hS, ↓reduceIte]
        exact ⟨hcen_s, hb_sC, hv0_sC, hcen_e', hb_eC, fun _ ↦ hv0_eC⟩

/-! ### Compiled Algorithm 1 in the linear-span component-oracle model (`G = 0`, `u₀ = 0`) -/

private noncomputable def srFinalTrace {n : ℕ} (hn : 0 < n) (L R eps : ℝ)
    (ω : SRSample n L R eps) : LinTrace n × (ℕ → ℝ) :=
  let S := totalStages L R eps
  let lam := stageLam R eps S
  let fin := emitSRRun hn L R eps (S + 1) ω
  let meanX := emitMeanOp fin.x fin.tr
  let outW := (1 + L⁻¹ * lam)⁻¹ • ((fin.x - L⁻¹ • meanX.2) + L⁻¹ • fin.b)
  (meanX.1, outW)

/-- Deterministic linear-span component-oracle compilation of Algorithm 1 on `G = 0, u₀ = 0` for
a fixed random seed `ω`. -/
noncomputable def srDetAlg (n d : ℕ) (hn : 0 < n) (L R eps : ℝ) (ω : SRSample n L R eps) :
    DetComponentAlg n d :=
  let res := srFinalTrace hn L R eps ω
  toDetAlg res.1 res.2

/-- For every seed `ω`, the compiled Algorithm 1 satisfies the linear-span oracle restriction. -/
theorem srDetAlg_isLinearSpan (n d : ℕ) (hn : 0 < n) (L R eps : ℝ) (ω : SRSample n L R eps) :
    (srDetAlg n d hn L R eps ω).IsLinearSpan :=
  toDetAlg_isLinearSpan _ _

private theorem srB_totalStages_succ {n d : ℕ}
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (L R eps : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (ω : SRSample n L R eps) :
    srB F G L R eps u₀ (totalStages L R eps + 1) ω =
      srB F G L R eps u₀ (totalStages L R eps) ω.1 := by
  rcases ω with ⟨ω', samp⟩
  rw [srB_succ, srStep_def]
  by_cases hK : totalStages L R eps < switchStage n L R eps <;> simp [srB_apply, hK]

/-- On `G = 0, u₀ = 0`, the compiled algorithm outputs the exact final corrected iterate
`srOutputY` of Algorithm 1. -/
theorem srDetAlg_output_eq {n d : ℕ} (hn : 0 < n) {L R eps : ℝ}
    (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : SRSample n L R eps) :
    (srDetAlg n d hn L R eps ω).output F = srOutputY F (fun _ ↦ {0}) L R eps 0 ω := by
  set S := totalStages L R eps
  set lam := stageLam R eps S
  have hlam : 0 < lam := stageLam_pos hR heps S
  rcases emitSRRun_spec hn hL hR heps F (S + 1) ω with ⟨hx_s, hb_s, _, hx_e, hb_e, _⟩
  set fin := emitSRRun hn L R eps (S + 1) ω
  rcases emitMeanOp_spec F fin.x fin.tr hx_s with ⟨⟨ext, hext, _⟩, _, hmean_e⟩
  set meanX := emitMeanOp fin.x fin.tr
  have hx_e' : evalVec F meanX.1 fin.x = srX F (fun _ ↦ {0}) L R eps 0 (S + 1) ω := by
    rw [hext, evalVec_append F ext fin.tr hx_s, hx_e, srX_apply]
  have hb_e' : evalVec F meanX.1 fin.b = srB F (fun _ ↦ {0}) L R eps 0 S ω.1 := by
    rw [hext, evalVec_append F ext fin.tr hb_s, hb_e, ← srB_apply, srB_totalStages_succ]
  have hmean_e' : evalVec F meanX.1 meanX.2 =
      meanOp F (srX F (fun _ ↦ {0}) L R eps 0 (S + 1) ω) := by
    rw [hmean_e, hx_e, srX_apply]
  rw [srDetAlg, toDetAlg_output]
  change evalVec F meanX.1 ((1 + L⁻¹ * lam)⁻¹ • ((fin.x - L⁻¹ • meanX.2) + L⁻¹ • fin.b)) = _
  rw [srOutputY_def, resolvent_regOp_zero hlam.le (inv_pos.2 hL), evalVec_smul, evalVec_add,
    evalVec_sub, evalVec_smul, evalVec_smul, hx_e', hb_e', hmean_e']

/-- Exact pathwise component query count of the compiled Algorithm 1: the sum of all per-stage
component costs `srStageCompCost` plus `n` component calls for the final correction. -/
theorem srDetAlg_queryCount_eq {n d : ℕ} (hn : 0 < n) (L R eps : ℝ)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ω : SRSample n L R eps) :
    (((srDetAlg n d hn L R eps ω).queryCount F : ℕ∞) : ℝ≥0∞) =
      ENNReal.ofReal
        ((∑ s : Fin (totalStages L R eps + 1),
          srStageCompCost n L R eps s.1 (stageProj (Nat.succ_le_of_lt s.2) ω).2) + (n : ℝ)) := by
  rw [srDetAlg, toDetAlg_queryCount]
  set fin := emitSRRun hn L R eps (totalStages L R eps + 1) ω
  change (((emitMeanOp fin.x fin.tr).1.length : ℕ∞) : ℝ≥0∞) = _
  rw [show (((emitMeanOp fin.x fin.tr).1.length : ℕ∞) : ℝ≥0∞) =
        ENNReal.ofReal ((emitMeanOp fin.x fin.tr).1.length : ℝ) by simp [ENNReal.ofReal_natCast]]
  congr 1
  rw [emitMeanOp_length, Nat.cast_add, emitSRRun_length_eq_sum]

/-- Algorithm 1 packaged as a randomized component-oracle algorithm on `SRSample n L R eps`. -/
noncomputable def srRandAlg (n d : ℕ) (hn : 0 < n) (L R eps : ℝ) :
    RandComponentAlg (SRSample n L R eps) n d where
  alg := srDetAlg n d hn L R eps
  measurable_queryCount := fun _ ↦ Measurable.of_discrete
  measurable_output := fun _ ↦ Measurable.of_discrete

/-- For each random seed `ω`, `srRandAlg` executes the deterministic compiled algorithm `srDetAlg`.
-/
@[simp]
theorem srRandAlg_alg (n d : ℕ) (hn : 0 < n) (L R eps : ℝ) (ω : SRSample n L R eps) :
    (srRandAlg n d hn L R eps).alg ω = srDetAlg n d hn L R eps ω := by
  rfl

/-- Algorithm 1 is a randomized linear-span component-oracle algorithm on `G = 0, u₀ = 0`. -/
theorem srRandAlg_isLinearSpan (n d : ℕ) (hn : 0 < n) (L R eps : ℝ) :
    (srRandAlg n d hn L R eps).IsLinearSpan := by
  rw [RandComponentAlg.isLinearSpan_iff]
  intro ω
  exact srDetAlg_isLinearSpan n d hn L R eps ω

/-- Expected residual guarantee for the compiled linear-span Algorithm 1 on `G = 0, u₀ = 0`. -/
theorem srRandAlg_expectedResidual_le {n d : ℕ} {L R eps : ℝ}
    {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : MainAssumption L R F (fun _ ↦ {0}) 0) (heps : 0 < eps) :
    expectedResidual (srMeasure n L R eps) (srRandAlg n d h.hn L R eps) F ≤
      ENNReal.ofReal ((29 / 32 : ℝ) * eps) := by
  have := isProbabilityMeasure_srMeasure h.hn L R eps
  refine expectedResidual_le_of_integral_le Integrable.of_finite ?_
  have hEq :
      (fun ω : SRSample n L R eps ↦ ‖meanOp F (((srRandAlg n d h.hn L R eps).alg ω).output F)‖) =
        fun ω ↦ ‖meanOp F (srOutputY F (fun _ ↦ {0}) L R eps 0 ω) +
          srOutputG F (fun _ ↦ {0}) L R eps 0 ω‖ := by
    funext ω
    have hg0 : srOutputG F (fun _ ↦ {0}) L R eps 0 ω = 0 := srOutputG_mem h heps ω
    change ‖meanOp F ((srDetAlg n d h.hn L R eps ω).output F)‖ = _
    rw [srDetAlg_output_eq h.hn h.hL h.hR heps F ω, hg0, add_zero]
  rw [hEq]
  exact sr_expected_norm_residual_le h heps

/-- Expected component-query cost of the compiled linear-span Algorithm 1 is bounded by the
expected `srCompCost` accounted in Theorem 1. -/
theorem srRandAlg_expectedCost_le_srCompCost {n d : ℕ} (hn : 0 < n) (L R eps : ℝ)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    expectedCost (srMeasure n L R eps) (srRandAlg n d hn L R eps) F ≤
      ENNReal.ofReal (∫ ω, srCompCost n L R eps ω ∂srMeasure n L R eps) := by
  have := isProbabilityMeasure_srMeasure hn L R eps
  rw [expectedCost_def]
  have hpt :
      (fun ω : SRSample n L R eps ↦ (((srRandAlg n d hn L R eps).alg ω).queryCount F : ℝ≥0∞)) =
        fun ω ↦ ENNReal.ofReal ((srFinalTrace hn L R eps ω).1.length : ℝ) := by
    funext ω
    change (((srDetAlg n d hn L R eps ω).queryCount F : ℕ∞) : ℝ≥0∞) = _
    rw [srDetAlg, toDetAlg_queryCount]
    simp [ENNReal.ofReal_natCast]
  rw [hpt, ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlhs :
      ∫ ω, ((srFinalTrace hn L R eps ω).1.length : ℝ) ∂srMeasure n L R eps =
        (∑ s ∈ Finset.range (totalStages L R eps + 1),
          ∫ samp, srStageCompCost n L R eps s samp ∂stageMeasure n L R eps s) + (n : ℝ) := by
    have hfun :
        (fun ω : SRSample n L R eps ↦ ((srFinalTrace hn L R eps ω).1.length : ℝ)) =
          fun ω ↦ ((emitSRRun hn L R eps (totalStages L R eps + 1) ω).tr.length : ℝ) + (n : ℝ) := by
      funext ω
      change ((emitMeanOp _ _).1.length : ℝ) = _
      rw [emitMeanOp_length, Nat.cast_add]
    rw [hfun, integral_add Integrable.of_finite (integrable_const _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, srMeasure_def, integral_emitSRRun_length hn L R eps]
  have hrhs :
      ∫ ω, srCompCost n L R eps ω ∂srMeasure n L R eps =
        (∑ s ∈ Finset.range (totalStages L R eps + 1),
          ∫ samp, srStageCompCost n L R eps s samp ∂stageMeasure n L R eps s) + 2 * (n : ℝ) := by
    simp_rw [srCompCost_def]
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, integral_srTotalStageCompCost hn L R eps]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Expected component-query cost guarantee for the compiled linear-span Algorithm 1. -/
theorem srRandAlg_expectedCost_le {n d : ℕ} {L R eps : ℝ}
    (hn : 0 < n) (hL : 0 < L) (hR : 0 < R) (heps : 0 < eps)
    (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    expectedCost (srMeasure n L R eps) (srRandAlg n d hn L R eps) F ≤
      ENNReal.ofReal (16000 * ((n : ℝ) + Real.sqrt (n : ℝ) * L * R / eps)) :=
  (srRandAlg_expectedCost_le_srCompCost hn L R eps F).trans
    (ENNReal.ofReal_le_ofReal (sr_expected_compCost_le hn hL hR heps))

/-! ### Corollary 3: Matching `Θ(n + √n L R / ε)` complexity -/

universe u

/-- Corollary 3 (`cor:optimal`): for `0 < ε ≤ L R / 2`, the worst-case expected component oracle
complexity of finite-sum monotone inclusions is `Θ(n + √n L R / ε)` within the randomized
linear-span component-oracle model (extended with `G`-resolvents for general `G`), with Algorithm 1
matching the lower bound and being linear-span on the lower-bound subclass `G = 0, u₀ = 0`. -/
theorem corollary_optimal_complexity :
    ∃ c_lo c_hi : ℝ, 0 < c_lo ∧ 0 < c_hi ∧
      ∀ {n : ℕ} {L R eps : ℝ},
        0 < n → 0 < L → 0 < R → 0 < eps → eps ≤ L * R / 2 →
          (∀ {d : ℕ}
              {F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
              {G : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
              {u₀ : EuclideanSpace ℝ (Fin d)},
            MainAssumption L R F G u₀ →
              (∀ ω, srOutputG F G L R eps u₀ ω ∈ G (srOutputY F G L R eps u₀ ω)) ∧
              rmsNorm (srMeasure n L R eps)
                (fun ω ↦ meanOp F (srOutputY F G L R eps u₀ ω) +
                  srOutputG F G L R eps u₀ ω) ≤ (29 / 32 : ℝ) * eps ∧
              rmsNorm (srMeasure n L R eps)
                (fun ω ↦ meanOp F (srOutputY F G L R eps u₀ ω) +
                  srOutputG F G L R eps u₀ ω) < eps ∧
              ∫ ω, srCompCost n L R eps ω ∂srMeasure n L R eps ≤
                c_hi * ((n : ℝ) + Real.sqrt (n : ℝ) * L * R / eps) ∧
              srResCost n L R eps ≤
                c_hi * ((n : ℝ) + Real.sqrt (n : ℝ) * L * R / eps)) ∧
          (∀ (hn : 0 < n) (d : ℕ),
            (srRandAlg n d hn L R eps).IsLinearSpan ∧
            ∀ (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
              MainAssumption L R F (fun _ ↦ {0}) 0 →
                expectedResidual (srMeasure n L R eps) (srRandAlg n d hn L R eps) F ≤
                  ENNReal.ofReal eps ∧
                expectedCost (srMeasure n L R eps) (srRandAlg n d hn L R eps) F ≤
                  ENNReal.ofReal (c_hi * ((n : ℝ) + Real.sqrt (n : ℝ) * L * R / eps))) ∧
          (∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
              (M : ℝ) (Ralg : ∀ d : ℕ, RandComponentAlg Ω n d),
            (∀ d, (Ralg d).IsLinearSpan) →
            (∀ (d : ℕ) (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
              MainAssumption L R F (fun _ ↦ {0}) 0 →
              (∀ i, IsAffineOperator (F i)) →
              (∀ i, IsMonotoneOperator (F i)) →
              expectedResidual μ (Ralg d) F ≤ ENNReal.ofReal eps) →
            (∀ (d : ℕ) (F : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
              MainAssumption L R F (fun _ ↦ {0}) 0 →
              (∀ i, IsAffineOperator (F i)) →
              (∀ i, IsMonotoneOperator (F i)) →
              expectedCost μ (Ralg d) F ≤ ENNReal.ofReal M) →
            c_lo * ((n : ℝ) + Real.sqrt (n : ℝ) * L * R / eps) ≤ M) := by
  refine ⟨1 / 64, 16000, by norm_num, by norm_num, ?_⟩
  intro n L R eps hn hL hR heps heps_le
  refine ⟨?_, ?_, ?_⟩
  · intro d F G u₀ h
    have hcomp := sr_expected_compCost_le h.hn h.hL h.hR heps
    have hres := sr_resCost_le h.hn h.hL h.hR heps
    have hnn : 0 ≤ (n : ℝ) + Real.sqrt (n : ℝ) * L * R / eps := by positivity
    exact ⟨srOutputG_mem h heps, sr_final_residual_le h heps, sr_final_residual_lt h heps,
      hcomp, by linarith⟩
  · intro hn' d
    refine ⟨srRandAlg_isLinearSpan n d hn' L R eps, fun F hF ↦ ⟨?_, ?_⟩⟩
    · exact (srRandAlg_expectedResidual_le hF heps).trans
        (ENNReal.ofReal_le_ofReal (by linarith))
    · exact srRandAlg_expectedCost_le hn' hL hR heps F
  · intro Ω _ μ _ M Ralg hspan hres hcost
    exact theorem_lower_bound_of_isLinearSpan μ Ralg hn hL hR heps heps_le hspan hres hcost

/-! ### Genuine non-vacuity witness for Assumption 1 -/

/-- Standing Assumption 1 is jointly inhabited on a genuine constrained, non-cocoercive,
set-valued finite-sum instance in `ℝ²` (`n = 2`, `L = 1`, `R = 1`): skew-symmetric mean with
nonzero opposite component offsets and the normal cone of the closed unit ball. -/
theorem exists_nontrivial_mainAssumption :
    ∃ (F : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (u₀ : EuclideanSpace ℝ (Fin 2)),
      MainAssumption 1 1 F G u₀ ∧
      (∀ β > 0, ¬ IsCocoercive β (meanOp F)) ∧
      (∃ g₁ ∈ G u₀, ∃ g₂ ∈ G u₀, g₁ ≠ g₂) := by
  let F : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
    WithLp.toLp 2 ![x.ofLp 1 + (if i = 0 then (1 : ℝ) else -1), -x.ofLp 0]
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  let G : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
    VariationalAnalysis.convexNormalCone C
  let u₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hmean : ∀ x : EuclideanSpace ℝ (Fin 2),
      meanOp F x = WithLp.toLp 2 ![x.ofLp 1, -x.ofLp 0] := by
    intro x; ext j
    fin_cases j <;> simp [F, meanOp_apply, Fin.sum_univ_two] <;> ring
  have hF_mono : IsMonotoneOperator (meanOp F) := by
    rw [isMonotoneOperator_iff]
    intro x y
    rw [hmean x, hmean y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring_nf; exact le_rfl
  have hG_max : IsMaximalMonotone G :=
    isMaximalMonotone_convexNormalCone ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
      Metric.isClosed_closedBall (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hF_msl : IsMeanSquareLipschitz 1 F := by
    rw [isMeanSquareLipschitz_iff]
    intro x y
    have hcomp : ∀ i : Fin 2, ‖F i x - F i y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      intro i
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [F, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    simp only [Fin.sum_univ_two, hcomp, one_pow, one_mul]
    linarith
  have hu0_norm : ‖u₀‖ = 1 := by simp [u₀]
  have hzero_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ zeroSet (opAdd (ofFun (meanOp F)) G) := by
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    refine ⟨meanOp F 0, by simp [mem_ofFun_iff], 0,
      VariationalAnalysis.zero_mem_convexNormalCone (Metric.mem_closedBall_self (by norm_num)), ?_⟩
    rw [hmean 0, add_zero]; ext j; fin_cases j <;> simp
  have hmain : MainAssumption 1 1 F G u₀ :=
    { hn := by norm_num
      hL := by norm_num
      hR := by norm_num
      hF_mono := hF_mono
      hG_max := hG_max
      hF_msl := hF_msl
      hexists_zero := ⟨0, hzero_mem, by simp [hu0_norm]⟩ }
  refine ⟨F, G, u₀, hmain, ?_, ?_⟩
  · intro β hβ hcoc
    have hineq := (isCocoercive_iff.1 hcoc) u₀ 0
    have hFu0 : meanOp F u₀ - meanOp F 0 = WithLp.toLp 2 ![(0 : ℝ), -1] := by
      rw [hmean u₀, hmean 0]; ext j; fin_cases j <;> simp [u₀]
    have hnorm : ‖meanOp F u₀ - meanOp F 0‖ ^ 2 = 1 := by
      rw [hFu0, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have hinner : ⟪meanOp F u₀ - meanOp F 0, u₀ - 0⟫ = 0 := by
      rw [hFu0, sub_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [u₀]
    rw [hnorm, hinner, mul_one] at hineq
    linarith
  · have hu0_mem : u₀ ∈ C := by rw [Metric.mem_closedBall, dist_zero_right, hu0_norm]
    refine ⟨0, VariationalAnalysis.zero_mem_convexNormalCone hu0_mem, u₀, ?_, ?_⟩
    · change u₀ ∈ VariationalAnalysis.convexNormalCone C u₀
      rw [VariationalAnalysis.convexNormalCone_of_mem hu0_mem]
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      rw [inner_sub_right, real_inner_self_eq_norm_sq, hu0_norm, one_pow]
      have hcs : ⟪u₀, y⟫ ≤ ‖u₀‖ * ‖y‖ := real_inner_le_norm u₀ y
      rw [hu0_norm, one_mul] at hcs
      linarith
    · intro h0
      simp [← h0] at hu0_norm

end

end Papers.arxiv_2610_05038
