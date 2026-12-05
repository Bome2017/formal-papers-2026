module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffroy Couteau, Nikolas Melissaris,
   Tamara Paris, "Interactive Proofs of Proximity for Model Evaluation", arXiv:2609.32007,
   https://arxiv.org/abs/2609.32007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32007.OneRoundSubprotocol
public import Papers.arxiv_2609_32007.ProtocolReductions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Doubly-Sublinear Interactive Proofs of Proximity for Hamming Weight (`arXiv:2609.32007`, §3)

This module formalizes Section 3 (and the informal main theorem of Section 1) of `arXiv:2609.32007`
under pure standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Deduplicated oracle caching & Sample-And-Verify compiler** (`queryVecDedup`, `depFinPMF`,
   `sampleAndVerify`, Figure 1, `hamming_weight.tex:30-53`) and **Theorem 3.1**
   (`sampleAndVerify_spec`, `sampleAndVerify_isHWIPP`,
   `hamming_weight.tex:55-145`; informal theorem `intro.tex:55`).
2. **Corollary 3.2** (`logRoundHWIPP`, `logRoundHW_isHWIPP`, `logRoundHW_isDoublySublinear`,
`hamming_weight.tex:150-154`): logarithmic-round tolerant dsIPP for
   Hamming weight with `O(log(1 / g))` rounds, `O(1 / g)` verifier queries, `O(1 / g²)` prover
   queries, and `O(log n + polylog(1 / g) / g)` communication.
3. **Theorem 3.4** (`oneRoundHWIPP`, `oneRoundHW_isHWIPP`, `oneRoundHW_isDoublySublinear`,
`hamming_weight.tex:168-250`): single-round (`rounds = 1`) tolerant
   dsIPP for Hamming weight with `Õ(1 / g^{4/3})` verifier queries, `O(1 / g²)` honest-prover
   queries, and `O(log n) + Õ(1 / g^{4/3})` communication.
4. **Proposition 3.5** (`hw_query_lower_bounds`, `hw_prover_query_lb_of_subquadratic_verifier`,
`hamming_weight.tex:281-381`): matching tolerant query
   lower bounds `Q_V ≥ 1 / (18 g)` and `Q_V + Q_P ≥ 1 / (567 g²)` across `0 ≤ ε_c < ε_f ≤ 1 / 4`,
   `1 / g² ≤ n`, and `Q_P = Ω(1 / g²)` whenever `Q_V = o(1 / g²)`.
5. **Proposition 3.6 & Remark 3.7** (`hw_no_perfect_completeness`,
   `hw_no_perfect_completeness_dsIPP`, `hamming_weight.tex:386-450`): `Q_V + Q_P > min(σ, n - σ)`
   lower bound for any perfectly complete tolerant IPP for `HW_n(σ)` when
   `ε_f < max(σ / n, 1 - σ / n)`, implying `Q_V + Q_P = Ω(n)` and ruling out doubly-sublinear IPPs.
-/

public section

namespace Papers.arxiv_2609_32007

open Filter Finset PaperLib PaperLib.Probability
open scoped ENNReal Topology

/-! ### Reusable helpers: deduplicated batch queries and finite dependent product `PMF`s -/

/-- Query `orc : Q → A` on a vector `pts : Fin m → Q` while issuing at most one oracle query per
distinct point (caching previously queried points in an association list). -/
def queryVecDedupAux {Q A X : Type} [DecidableEq Q] :
    ∀ {m : ℕ}, (Fin m → Q) → List (Q × A) → OracleProg Q A X (Fin m → A)
  | 0, _, _ => .ret Fin.elim0
  | _ + 1, pts, cache =>
    let q0 := pts 0
    match cache.lookup q0 with
    | some a0 =>
      (queryVecDedupAux (fun j ↦ pts j.succ) cache).andThen fun rest ↦
        .ret (Fin.cons a0 rest)
    | none =>
      .query q0 fun a0 ↦
        (queryVecDedupAux (fun j ↦ pts j.succ) ((q0, a0) :: cache)).andThen fun rest ↦
          .ret (Fin.cons a0 rest)

/-- Query `orc : Q → A` on `pts : Fin m → Q`, querying each distinct point at most once (so total
distinct queries are at most `#(univ.image pts) ≤ min m |Q|`). -/
def queryVecDedup {Q A X : Type} [DecidableEq Q] {m : ℕ} (pts : Fin m → Q) :
    OracleProg Q A X (Fin m → A) :=
  queryVecDedupAux pts []

/-- Full evaluation, distinct-query, sample, and outcome specification for `queryVecDedup`. -/
theorem queryVecDedup_spec {Q A X : Type} [DecidableEq Q] {m : ℕ} (orc : Q → A) (D : PMF X)
    (pts : Fin m → Q) :
    (queryVecDedup (X := X) pts).eval orc D = PMF.pure (fun j ↦ orc (pts j)) ∧
      (∀ seen (post : (Fin m → A) → Finset Q → Prop),
        post (fun j ↦ orc (pts j)) (seen ∪ univ.image pts) →
        (queryVecDedup (X := X) pts).DistinctQueryPost orc seen post) ∧
      (∀ s (post : (Fin m → A) → ℕ → Prop),
        post (fun j ↦ orc (pts j)) s →
        (queryVecDedup (X := X) pts).SampleBudget orc s post) ∧
      (∀ post : (Fin m → A) → Prop,
        post (fun j ↦ orc (pts j)) →
        (queryVecDedup (X := X) pts).ForallOutcomes orc post) := by
  have haux : ∀ {r : ℕ} (p : Fin r → Q) (cache : List (Q × A)),
      (∀ q a, cache.lookup q = some a → orc q = a) →
      (queryVecDedupAux (X := X) p cache).eval orc D = PMF.pure (fun j ↦ orc (p j)) ∧
        (∀ seen (post : (Fin r → A) → Finset Q → Prop),
          (∀ q, (cache.lookup q).isSome → q ∈ seen) →
          post (fun j ↦ orc (p j)) (seen ∪ univ.image p) →
          (queryVecDedupAux (X := X) p cache).DistinctQueryPost orc seen post) ∧
        (∀ s (post : (Fin r → A) → ℕ → Prop),
          post (fun j ↦ orc (p j)) s →
          (queryVecDedupAux (X := X) p cache).SampleBudget orc s post) ∧
        (∀ post : (Fin r → A) → Prop,
          post (fun j ↦ orc (p j)) →
          (queryVecDedupAux (X := X) p cache).ForallOutcomes orc post) := by
    intro r
    induction r with
    | zero =>
      intro p _ _
      have heq : (fun j : Fin 0 ↦ orc (p j)) = Fin.elim0 := funext fun j ↦ j.elim0
      simp only [queryVecDedupAux, OracleProg.eval_ret, heq, image_eq_empty.mpr univ_eq_empty,
        union_empty, OracleProg.distinctQueryPost_ret, OracleProg.sampleBudget_ret,
        OracleProg.forallOutcomes_ret, true_and]
      exact ⟨fun _ _ _ h ↦ h, fun _ _ h ↦ h, fun _ h ↦ h⟩
    | succ r ih =>
      intro p cache hok
      have hcons : Fin.cons (orc (p 0)) (fun j : Fin r ↦ orc (p j.succ)) =
          fun i : Fin (r + 1) ↦ orc (p i) :=
        funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
      have hunion_hit : ∀ seen : Finset Q, p 0 ∈ seen →
          seen ∪ univ.image (fun j : Fin r ↦ p j.succ) = seen ∪ univ.image p := by
        intro seen h0; ext q
        simp only [mem_union, mem_image, mem_univ, true_and]
        constructor
        · rintro (hq | ⟨j, rfl⟩)
          · exact Or.inl hq
          · exact Or.inr ⟨j.succ, rfl⟩
        · rintro (hq | ⟨i, rfl⟩)
          · exact Or.inl hq
          · exact Fin.cases (Or.inl h0) (fun j ↦ Or.inr ⟨j, rfl⟩) i
      have hunion_miss : ∀ seen : Finset Q,
          insert (p 0) seen ∪ univ.image (fun j : Fin r ↦ p j.succ) = seen ∪ univ.image p := by
        intro seen; ext q
        simp only [mem_union, mem_insert, mem_image, mem_univ, true_and]
        constructor
        · rintro ((rfl | hq) | ⟨j, rfl⟩)
          · exact Or.inr ⟨0, rfl⟩
          · exact Or.inl hq
          · exact Or.inr ⟨j.succ, rfl⟩
        · rintro (hq | ⟨i, rfl⟩)
          · exact Or.inl (Or.inr hq)
          · exact Fin.cases (Or.inl (Or.inl rfl)) (fun j ↦ Or.inr ⟨j, rfl⟩) i
      dsimp only [queryVecDedupAux]
      cases hlk : cache.lookup (p 0) with
      | some a0 =>
        have ha0 : a0 = orc (p 0) := (hok (p 0) a0 hlk).symm
        subst ha0
        obtain ⟨he, hd, hs, hf⟩ := ih (fun j ↦ p j.succ) cache hok
        refine ⟨?_, fun seen post hseen hpost ↦ ?_, fun s post hpost ↦ ?_, fun post hpost ↦ ?_⟩
        · simp only [OracleProg.eval_andThen, he, PMF.pure_bind, OracleProg.eval_ret, hcons]
        · have hp0 : p 0 ∈ seen := hseen (p 0) (by simp [hlk])
          refine OracleProg.distinctQueryPost_andThen (hd seen _ hseen ?_)
          simpa only [OracleProg.distinctQueryPost_ret, hcons, hunion_hit seen hp0] using hpost
        · refine OracleProg.sampleBudget_andThen (hs s _ ?_)
          simpa only [OracleProg.sampleBudget_ret, hcons] using hpost
        · refine OracleProg.forallOutcomes_andThen (hf _ ?_)
          simpa only [OracleProg.forallOutcomes_ret, hcons] using hpost
      | none =>
        have hok' : ∀ q a, (((p 0, orc (p 0)) :: cache).lookup q = some a) → orc q = a := by
          intro q a h
          rw [List.lookup_cons] at h
          by_cases hqp : (q == p 0) = true
          · simp only [hqp] at h
            have hq : q = p 0 := eq_of_beq hqp
            have ha : orc (p 0) = a := Option.some.inj h
            rw [hq, ha]
          · simp only [hqp] at h; exact hok q a h
        obtain ⟨he, hd, hs, hf⟩ := ih (fun j ↦ p j.succ) ((p 0, orc (p 0)) :: cache) hok'
        refine ⟨?_, fun seen post hseen hpost ↦ ?_, fun s post hpost ↦ ?_, fun post hpost ↦ ?_⟩
        · simp only [OracleProg.eval_query, OracleProg.eval_andThen, he, PMF.pure_bind,
            OracleProg.eval_ret, hcons]
        · rw [OracleProg.distinctQueryPost_query]
          refine OracleProg.distinctQueryPost_andThen (hd (insert (p 0) seen) _ (fun q hq ↦ ?_) ?_)
          · rw [List.lookup_cons] at hq
            by_cases hqp : (q == p 0) = true
            · exact mem_insert.mpr (Or.inl (eq_of_beq hqp))
            · simp only [hqp] at hq; exact mem_insert_of_mem (hseen q hq)
          · simpa only [OracleProg.distinctQueryPost_ret, hcons, hunion_miss seen] using hpost
        · rw [OracleProg.sampleBudget_query]
          refine OracleProg.sampleBudget_andThen (hs s _ ?_)
          simpa only [OracleProg.sampleBudget_ret, hcons] using hpost
        · rw [OracleProg.forallOutcomes_query]
          refine OracleProg.forallOutcomes_andThen (hf _ ?_)
          simpa only [OracleProg.forallOutcomes_ret, hcons] using hpost
  obtain ⟨he, hd, hs, hf⟩ := haux pts [] fun _ _ h ↦ by simp at h
  exact ⟨he, fun seen post hp ↦ hd seen post (fun _ h ↦ by simp at h) hp, hs, hf⟩

/-- The image cardinality `#(univ.image pts)` of `pts : Fin m → Q` is at most `min m |Q|`. -/
theorem queryVecDedup_queryBudget {Q A X : Type} [DecidableEq Q] (pred : Q → Bool)
    (orc : Q → A) {m : ℕ} (pts : Fin m → Q) (rem : ℕ) {post : (Fin m → A) → ℕ → Prop}
    (hpost : ∀ r, rem ≤ r → post (fun j ↦ orc (pts j)) r) :
    (queryVecDedup (X := X) pts).QueryBudget pred orc (m + rem) post := by
  have haux : ∀ {k : ℕ} (p : Fin k → Q) (cache : List (Q × A)),
      (∀ q a, cache.lookup q = some a → orc q = a) →
      ∀ {post' : (Fin k → A) → ℕ → Prop}, (∀ r, rem ≤ r → post' (fun j ↦ orc (p j)) r) →
        (queryVecDedupAux (X := X) p cache).QueryBudget pred orc (k + rem) post' := by
    intro k; induction k with
    | zero =>
      intro p _ _ post' hp
      have heq : (fun j : Fin 0 ↦ orc (p j)) = Fin.elim0 := funext fun j ↦ j.elim0
      simpa only [queryVecDedupAux, zero_add, OracleProg.queryBudget_ret, ← heq] using hp rem le_rfl
    | succ k ih =>
      intro p cache hok post' hp
      have hcons : ∀ a : A, a = orc (p 0) →
          Fin.cons a (fun j : Fin k ↦ orc (p j.succ)) = fun i : Fin (k + 1) ↦ orc (p i) :=
        fun a ha ↦ funext fun i ↦ Fin.cases ha (fun _ ↦ rfl) i
      dsimp only [queryVecDedupAux]
      rw [show k + 1 + rem = (k + rem) + 1 by omega]
      cases hlk : cache.lookup (p 0) with
      | some a =>
        exact (OracleProg.queryBudget_andThen (k := fun rest ↦ .ret (Fin.cons a rest))
          (q := k + rem) (post := fun v r ↦ v = (fun i ↦ orc (p i)) ∧ rem ≤ r)
          (ih (fun j ↦ p j.succ) cache hok fun r hr ↦
            ⟨hcons a (hok (p 0) a hlk).symm, hr⟩)).mono (Nat.le_succ (k + rem))
          (fun _ r₁ r₂ ⟨hv, h1⟩ h12 ↦ hv ▸ hp r₂ (h1.trans h12))
      | none =>
        have hok' : ∀ q a, ((p 0, orc (p 0)) :: cache).lookup q = some a → orc q = a := by
          intro q a h; rw [List.lookup_cons] at h
          by_cases hqp : (q == p 0) = true
          · simp only [hqp] at h; rw [eq_of_beq hqp, Option.some.inj h]
          · simp only [hqp] at h; exact hok q a h
        have hstep : (queryVecDedupAux (X := X) (fun j ↦ p j.succ) ((p 0, orc (p 0)) :: cache)
            |>.andThen fun rest ↦ .ret (Fin.cons (orc (p 0)) rest)).QueryBudget pred orc (k + rem)
            (fun v r ↦ v = (fun i ↦ orc (p i)) ∧ rem ≤ r) :=
          OracleProg.queryBudget_andThen (k := fun rest ↦ .ret (Fin.cons (orc (p 0)) rest))
            (q := k + rem) (post := fun v r ↦ v = (fun i ↦ orc (p i)) ∧ rem ≤ r)
            (ih (fun j ↦ p j.succ) _ hok' fun r hr ↦ ⟨hcons _ rfl, hr⟩)
        rw [OracleProg.queryBudget_query]
        split_ifs
        · exact hstep.mono le_rfl (fun _ r₁ r₂ ⟨hv, h1⟩ h12 ↦ hv ▸ hp r₂ (h1.trans h12))
        · exact hstep.mono (by omega) (fun _ r₁ r₂ ⟨hv, h1⟩ h12 ↦ hv ▸ hp r₂ (h1.trans h12))
  exact haux pts [] (fun _ _ h ↦ by simp at h) hpost

/-- The image cardinality `#(univ.image pts)` of `pts : Fin m → Q` is at most `min m |Q|`. -/
theorem card_image_le_min {Q : Type*} [Fintype Q] [DecidableEq Q] {m : ℕ} (pts : Fin m → Q) :
    #(univ.image pts) ≤ min m (Fintype.card Q) :=
  le_min ((card_image_le (s := univ)).trans (by simp))
    ((card_le_card (subset_univ _)).trans (by simp))

/-- Independent product `PMF` over a finite dependent tuple `∀ i : Fin k, α i`. -/
noncomputable def depFinPMF : ∀ {k : ℕ} {α : Fin k → Type},
    (∀ i : Fin k, PMF (α i)) → PMF (∀ i : Fin k, α i)
  | 0, _, _ => PMF.pure fun i ↦ i.elim0
  | _ + 1, _, fs =>
    (depFinPMF (fun j ↦ fs j.castSucc)).bind fun prev ↦
      (fs (Fin.last _)).map fun last i ↦ Fin.lastCases last prev i

/-- The `i`-th coordinate marginal of `depFinPMF fs` is `fs i`, and every supported tuple has each
coordinate in `(fs i).support`. -/
theorem depFinPMF_map_and_support :
    ∀ {k : ℕ} {α : Fin k → Type} (fs : ∀ i : Fin k, PMF (α i)),
      (∀ i : Fin k, (depFinPMF fs).map (fun v ↦ v i) = fs i) ∧
        (∀ v ∈ (depFinPMF fs).support, ∀ i : Fin k, v i ∈ (fs i).support)
  | 0, _, _ => ⟨fun i ↦ i.elim0, fun _ _ i ↦ i.elim0⟩
  | k + 1, α, fs => by
    obtain ⟨ih_m, ih_s⟩ := depFinPMF_map_and_support (fun j : Fin k ↦ fs j.castSucc)
    have hlast : (depFinPMF fs).map (fun v ↦ v (Fin.last k)) = fs (Fin.last k) := by
      dsimp only [depFinPMF]
      rw [PMF.map_bind]
      have hid : ∀ prev : ∀ j : Fin k, α j.castSucc,
          ((fs (Fin.last k)).map (fun last i ↦ Fin.lastCases (motive := α) last prev i)).map
            (fun v ↦ v (Fin.last k)) = fs (Fin.last k) := fun prev ↦ by
        rw [PMF.map_comp]
        have hfn : ((fun v : ∀ i : Fin (k + 1), α i ↦ v (Fin.last k)) ∘
            fun last i ↦ Fin.lastCases (motive := α) last prev i) = id := by
          funext last; simp
        rw [hfn, PMF.map_id]
      simp_rw [hid]
      ext x; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    have hcast : ∀ j : Fin k, (depFinPMF fs).map (fun v ↦ v j.castSucc) = fs j.castSucc := by
      intro j
      dsimp only [depFinPMF]
      rw [PMF.map_bind]
      have hc : ∀ prev : ∀ l : Fin k, α l.castSucc,
          ((fs (Fin.last k)).map (fun last i ↦ Fin.lastCases (motive := α) last prev i)).map
            (fun v ↦ v j.castSucc) = PMF.pure (prev j) := fun prev ↦ by
        rw [PMF.map_comp]
        have hfn : ((fun v : ∀ i : Fin (k + 1), α i ↦ v j.castSucc) ∘
            fun last i ↦ Fin.lastCases (motive := α) last prev i) = fun _ ↦ prev j := by
          funext last; simp
        rw [hfn]
        ext x; rw [PMF.map_apply, PMF.pure_apply]
        by_cases hx : x = prev j
        · subst hx; simp only [↓reduceIte]; exact PMF.tsum_coe _
        · simp [hx]
      simp_rw [hc]; exact ih_m j
    refine ⟨fun i ↦ Fin.lastCases hlast hcast i, fun v hv i ↦ ?_⟩
    dsimp only [depFinPMF] at hv
    rw [PMF.mem_support_bind_iff] at hv
    obtain ⟨prev, hprev, hlast'⟩ := hv
    rw [PMF.mem_support_map_iff] at hlast'
    obtain ⟨last, hlast_mem, rfl⟩ := hlast'
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa using hlast_mem
    · simpa using ih_s prev hprev j

/-! ### Section 3.1: Sample-And-Verify compiler and Theorem 3.1 -/

/-- Active/rejected verifier phase state in `sampleAndVerify`. -/
inductive SVPhase {m : ℕ} (VSub : Fin (m + 1) → Type) : Type
  /-- Initial round-0 phase prior to receiving the claimed sample weight. -/
  | init : SVPhase VSub
  /-- Active subprotocol execution phase for accepted weight claim `W`. -/
  | active (W : Fin (m + 1)) (sv : VSub W) : SVPhase VSub
  /-- Rejected terminal phase after a malformed or out-of-range weight claim. -/
  | reject : SVPhase VSub

/-- **Sample-And-Verify Protocol** (`\Pi_{\mathsf{SV}}`, Figure 1, `hamming_weight.tex:30-53`):
given a seed distribution `ν : PMF (Fin k)` specifying `h : Fin m → Fin n` via `evalH`, claimed
absolute weight `σ`, tolerance parameters `(ε_c, ε_f)`, and a family `sub W` of `rSub`-round exact
Hamming-weight IPPs on `Fin m` for claimed absolute weight `W.1`, builds a `(1 + rSub)`-round
protocol for Hamming-weight verification on `Fin n`. -/
noncomputable def sampleAndVerify (n m σ : ℕ) (ε_c ε_f : ℝ) {k : ℕ} (ν : PMF (Fin k))
    (evalH : Fin k → Fin m → Fin n) (rSub : ℕ)
    (sub : Fin (m + 1) → OracleProtocol (Fin m) Bool (Fin m) Bool PUnit)
    (hrounds : ∀ W, (sub W).rounds = rSub) :
    OracleProtocol (Fin n) Bool (Fin n) Bool PUnit :=
  let g := toleranceGap ε_c ε_f
  { rounds := 1 + rSub
    VState := Fin k × SVPhase (fun W ↦ (sub W).VState) × (∀ W : Fin (m + 1), (sub W).VState)
    PState := Option (Fin (m + 1) × (Fin m → Bool)) × (∀ W : Fin (m + 1), (sub W).PState)
    vInit := ν.bind fun sd ↦
      (depFinPMF fun W ↦ (sub W).vInit).map fun svAll ↦ (sd, SVPhase.init, svAll)
    pInit := (depFinPMF fun W ↦ (sub W).pInit).map fun spAll ↦ (none, spAll)
    vSend := fun r st ↦
      if hr0 : r.1 = 0 then
        .ret (encodeFin st.1, st)
      else
        match st.2.1 with
        | .active W sv =>
          let j : Fin (sub W).rounds := ⟨r.1 - 1, by rw [hrounds W]; omega⟩
          (((sub W).vSend j sv).mapOracle (evalH st.1) (fun _ b ↦ b)).andThen fun res ↦
            .ret (res.1, (st.1, .active W res.2, st.2.2))
        | _ => .ret ([], st)
    vRecv := fun r st mp ↦
      if hr0 : r.1 = 0 then
        match decodeFin (m + 1) mp with
        | none => (st.1, .reject, st.2.2)
        | some W =>
          if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
            (st.1, .active W (st.2.2 W), st.2.2)
          else
            (st.1, .reject, st.2.2)
      else
        match st.2.1 with
        | .active W sv =>
          let j : Fin (sub W).rounds := ⟨r.1 - 1, by rw [hrounds W]; omega⟩
          (st.1, .active W ((sub W).vRecv j sv mp), st.2.2)
        | ph => (st.1, ph, st.2.2)
    pRespond := fun r sp mv ↦
      if hr0 : r.1 = 0 then
        match decodeFin k mv with
        | none => .ret ([], sp)
        | some sd =>
          (queryVecDedup (evalH sd)).andThen fun y ↦
            let w := absHammingWeight y
            let W : Fin (m + 1) :=
              ⟨w, Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
            let nextOpt :=
              if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then some (W, y)
              else none
            .ret (encodeFin W, (nextOpt, sp.2))
      else
        match sp.1 with
        | none => .ret ([], sp)
        | some (W, y) =>
          let j : Fin (sub W).rounds := ⟨r.1 - 1, by rw [hrounds W]; omega⟩
          (((sub W).pRespond j (sp.2 W) mv).fromCache y).andThen fun res ↦
            .ret (res.1, (some (W, y), Function.update sp.2 W res.2))
    vDecide := fun st ↦
      match st.2.1 with
      | .active W sv => ((sub W).vDecide sv).mapOracle (evalH st.1) (fun _ b ↦ b)
      | _ => .ret false }

/-- Residual tail interaction of `sampleAndVerify` starting at round `1` in `.active W sv` equals
`sub W` executed on virtual string `y = x ∘ evalH sd` against the induced cheating prover. -/
private lemma sampleAndVerify_tail_sound {n m σ : ℕ} {ε_c ε_f : ℝ} {k : ℕ} (ν : PMF (Fin k))
    (evalH : Fin k → Fin m → Fin n) (rSub : ℕ)
    (sub : Fin (m + 1) → OracleProtocol (Fin m) Bool (Fin m) Bool PUnit)
    (hrounds : ∀ W, (sub W).rounds = rSub) (x : Fin n → Bool) (sd : Fin k) (W : Fin (m + 1))
    (svAll : ∀ W', (sub W').VState)
    (C : CheatingProver (1 + rSub)) (sc₁ : C.State) :
    let P := sampleAndVerify n m σ ε_c ε_f ν evalH rSub sub hrounds
    let Csub : CheatingProver (sub W).rounds :=
      { State := C.State
        init := PMF.pure sc₁
        respond := fun j sc mv ↦
          C.respond ⟨1 + j.1, Nat.add_lt_add_left (lt_of_lt_of_eq j.2 (hrounds W)) 1⟩ sc mv }
    (sub W).vInit.bind (fun sv₀ ↦
        P.runFrom x unitPMF C 1 (sd, SVPhase.active W sv₀, svAll) sc₁) =
      (sub W).runAgainst (fun i ↦ x (evalH sd i)) unitPMF Csub := by
  intro P Csub
  have hstep : ∀ (j : ℕ), j ≤ rSub → ∀ (sv : (sub W).VState) (sc : C.State),
      P.runFrom x unitPMF C (1 + j) (sd, SVPhase.active W sv, svAll) sc =
        (sub W).runFrom (fun i ↦ x (evalH sd i)) unitPMF Csub j sv sc := by
    intro j hj
    induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
    | _ _ ih =>
      intro sv sc
      by_cases hlt : j < rSub
      · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
        have hltS : j < (sub W).rounds := by rw [hrounds W]; exact hlt
        have hne0 : 1 + j ≠ 0 := by omega
        have hsub1 : 1 + j - 1 = j := by omega
        have hfin : (⟨1 + j - 1, by rw [hrounds W]; omega⟩ : Fin (sub W).rounds) = ⟨j, hltS⟩ := by
          ext; dsimp; omega
        refine (P.runFrom_lt x unitPMF C hltP _ _).trans
          (Eq.trans ?_ ((sub W).runFrom_lt (fun i ↦ x (evalH sd i)) unitPMF Csub hltS _ _).symm)
        dsimp only [P, sampleAndVerify]
        simp only [hne0, ↓reduceDIte, hfin, OracleProg.eval_andThen, OracleProg.eval_mapOracle,
          PMF.bind_bind, OracleProg.eval_ret, PMF.pure_bind]
        refine pmf_bind_congr _ fun resV _ ↦ ?_
        dsimp only [Csub]
        refine pmf_bind_congr _ fun resP _ ↦ ?_
        have hnext := ih (rSub - (j + 1)) (by omega) (j + 1) (by omega) rfl
          ((sub W).vRecv ⟨j, hltS⟩ resV.2 resP.1) resP.2
        rw [show 1 + (j + 1) = 1 + j + 1 by omega] at hnext
        exact hnext
      · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
        have hgeS : ¬ (j < (sub W).rounds) := by rw [hrounds W]; exact hlt
        refine (P.runFrom_ge x unitPMF C hgeP _ _).trans
          (Eq.trans ?_ ((sub W).runFrom_ge (fun i ↦ x (evalH sd i)) unitPMF Csub hgeS _ _).symm)
        dsimp only [P, sampleAndVerify]
        rw [OracleProg.eval_mapOracle]
  rw [(sub W).runAgainst_eq_bind]; dsimp only [Csub]
  refine pmf_bind_congr _ fun sv₀ _ ↦ ?_
  rw [PMF.pure_bind]
  simpa using hstep 0 (Nat.zero_le rSub) sv₀ sc₁

/-- Residual tail interaction of `sampleAndVerify` under the honest prover equals the honest
execution of `sub W` on `y = x ∘ evalH sd`. -/
private lemma sampleAndVerify_tail_honest {n m σ : ℕ} {ε_c ε_f : ℝ} {k : ℕ} (ν : PMF (Fin k))
    (evalH : Fin k → Fin m → Fin n) (rSub : ℕ)
    (sub : Fin (m + 1) → OracleProtocol (Fin m) Bool (Fin m) Bool PUnit)
    (hrounds : ∀ W, (sub W).rounds = rSub) (x : Fin n → Bool) (sd : Fin k) (W : Fin (m + 1))
    (sv : (sub W).VState) (svAll : ∀ W', (sub W').VState) (spAll : ∀ W', (sub W').PState) :
    let P := sampleAndVerify n m σ ε_c ε_f ν evalH rSub sub hrounds
    let y : Fin m → Bool := fun i ↦ x (evalH sd i)
    P.runFrom x unitPMF (P.honestStrategy x unitPMF) 1
        (sd, SVPhase.active W sv, svAll) (some (W, y), spAll) =
      (sub W).runFrom y unitPMF ((sub W).honestStrategy y unitPMF) 0 sv (spAll W) := by
  intro P y
  have hstep : ∀ (j : ℕ), j ≤ rSub → ∀ (sv' : (sub W).VState)
      (spMap : ∀ W', (sub W').PState),
      P.runFrom x unitPMF (P.honestStrategy x unitPMF) (1 + j)
          (sd, SVPhase.active W sv', svAll) (some (W, y), spMap) =
        (sub W).runFrom y unitPMF ((sub W).honestStrategy y unitPMF) j sv' (spMap W) := by
    intro j hj
    induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
    | _ _ ih =>
      intro sv' spMap
      by_cases hlt : j < rSub
      · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
        have hltS : j < (sub W).rounds := by rw [hrounds W]; exact hlt
        have hne0 : 1 + j ≠ 0 := by omega
        have hfin : (⟨1 + j - 1, by rw [hrounds W]; omega⟩ : Fin (sub W).rounds) = ⟨j, hltS⟩ := by
          ext; dsimp; omega
        refine (P.runFrom_honest_lt x x unitPMF hltP _ _).trans
          (Eq.trans ?_ ((sub W).runFrom_honest_lt y y unitPMF hltS _ _).symm)
        dsimp only [P, sampleAndVerify]
        simp only [hne0, ↓reduceDIte, hfin, OracleProg.eval_andThen, OracleProg.eval_mapOracle,
          OracleProg.eval_fromCache, PMF.bind_bind, OracleProg.eval_ret, PMF.pure_bind]
        refine pmf_bind_congr _ fun resV _ ↦ pmf_bind_congr _ fun resP _ ↦ ?_
        have hnext := ih (rSub - (j + 1)) (by omega) (j + 1) (by omega) rfl
          ((sub W).vRecv ⟨j, hltS⟩ resV.2 resP.1) (Function.update spMap W resP.2)
        rw [Function.update_self, show 1 + (j + 1) = 1 + j + 1 by omega] at hnext
        exact hnext
      · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
        have hgeS : ¬ (j < (sub W).rounds) := by rw [hrounds W]; exact hlt
        refine (P.runFrom_ge x unitPMF (P.honestStrategy x unitPMF) hgeP _ _).trans
          (Eq.trans ?_
            ((sub W).runFrom_ge y unitPMF ((sub W).honestStrategy y unitPMF) hgeS _ _).symm)
        dsimp only [P, sampleAndVerify]
        exact OracleProg.eval_mapOracle (evalH sd) (fun _ b ↦ b) x unitPMF _
  simpa using hstep 0 (Nat.zero_le rSub) sv spAll

/-- **Theorem 3.1 (Quantitative Sample-And-Verify Compiler)** (`\label{thm:dsIPP_hw}`,
`hamming_weight.tex:55-145`; informal main theorem `intro.tex:55`): given any `2`-independent
uniform hash family `evalH : Fin k → Fin m → Fin n` (`m ≥ 4 / (δ g²)`) and any `rSub`-round exact
Hamming-weight subprotocol family `sub` with proximity parameter `g / 4`, completeness error `δ_c`,
soundness error `δ_s`, verifier queries `qV`, and communication `cSub`, `sampleAndVerify` is a
`(1 + rSub)`-round `(ε_c, ε_f)`-IPP for `HW_n(σ)` with completeness error `δ + δ_c`, soundness
error `δ / 4 + δ_s`, verifier queries `qV`, honest-prover distinct queries `min m n ≤ m`, and
communication `⌈log₂ k⌉ + ⌈log₂(m + 1)⌉ + cSub` bits. -/
theorem sampleAndVerify_spec {n m σ k : ℕ} (hn : 0 < n) (hm : 0 < m) (hσ : σ ≤ n)
    {ε_c ε_f δ δ_c δ_s : ℝ} (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1) (hδ : 0 < δ)
    (hδc : 0 ≤ δ_c) (hδs : 0 ≤ δ_s)
    (hm_ge : 4 / (δ * (toleranceGap ε_c ε_f) ^ 2) ≤ (m : ℝ))
    (ν : PMF (Fin k)) (evalH : Fin k → Fin m → Fin n)
    (h1 : IsTIndependentPMF 1 (ν.map evalH)) (h2 : IsTIndependentPMF 2 (ν.map evalH))
    (rSub qV cSub : ℕ)
    (sub : Fin (m + 1) → OracleProtocol (Fin m) Bool (Fin m) Bool PUnit)
    (hrounds : ∀ W, (sub W).rounds = rSub)
    (hsub_qV : ∀ W y, (sub W).VerifierQueriesAtMost y qV)
    (hsub_sV : ∀ W y, (sub W).VerifierSamplesAtMost y 0)
    (hsub_sP : ∀ W y, (sub W).ProverSamplesAtMost y y 0)
    (hsub_comm : ∀ W y, (sub W).CommBitsAtMost y y cSub)
    (hsub_comp : ∀ (W : Fin (m + 1)) (y : Fin m → Bool),
      absHammingWeight y = W.1 → 1 - δ_c ≤ (sub W).honestAcceptProb y y unitPMF)
    (hsub_sound : ∀ (W : Fin (m + 1)) (y : Fin m → Bool),
      toleranceGap ε_c ε_f / 4 < hwDist y ((W.1 : ℝ) / (m : ℝ)) →
      ∀ C : CheatingProver (sub W).rounds, (sub W).acceptProbAgainst y unitPMF C ≤ δ_s) :
    let P := sampleAndVerify n m σ ε_c ε_f ν evalH rSub sub hrounds
    IsHWIPPWithErrors n σ ε_c ε_f (δ + δ_c) (δ / 4 + δ_s) P ∧
      P.rounds = 1 + rSub ∧
      (∀ x, P.VerifierQueriesAtMost x qV) ∧
      (∀ x, P.VerifierSamplesAtMost x 0) ∧
      (∀ x, P.ProverDistinctQueriesAtMost x x (min m n)) ∧
      (∀ x, P.ProverQueriesFilteredAtMost (fun _ ↦ true) x x m) ∧
      (∀ x, P.ProverSamplesAtMost x x 0) ∧
      (∀ x, P.CommBitsAtMost x x (Nat.clog 2 k + Nat.clog 2 (m + 1) + cSub)) := by
  intro P
  set g := toleranceGap ε_c ε_f with hg_def
  have hg : 0 < g := toleranceGap_pos hε
  have hmg2 : 4 / (m : ℝ) / g ^ 2 ≤ δ := by
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [div_div, div_le_iff₀ (mul_pos hm_r (sq_pos_of_pos hg))]
    rw [div_le_iff₀ (mul_pos hδ (sq_pos_of_pos hg))] at hm_ge
    nlinarith
  -- Pairwise-independent Chebyshev concentration of `relHammingWeight (x ∘ evalH sd)` around `wt
  -- x`.
  have hcheb : ∀ (x : Fin n → Bool) {τ : ℝ}, 0 < τ →
      ((ν.toOuterMeasure {sd : Fin k |
        τ ≤ |relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x|}).toReal) ≤
        1 / (4 * (m : ℝ) * τ ^ 2) := by
    intro x τ hτ
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let ind : Fin n → ℝ := fun idx ↦ if x idx = true then 1 else 0
    have hind : ∀ idx, ind idx ∈ Set.Icc (0 : ℝ) 1 := fun idx ↦ by
      dsimp [ind]; split_ifs <;> constructor <;> norm_num
    have hmean_x : (∑ idx : Fin n, ind idx) / (n : ℝ) = relHammingWeight x :=
      relHammingWeight_eq_ind_avg x ind fun _ ↦ rfl
    have hmean_y : ∀ h : Fin m → Fin n,
        (∑ i : Fin m, ind (h i)) / (m : ℝ) = relHammingWeight (fun i ↦ x (h i)) := fun h ↦
      relHammingWeight_eq_ind_avg (fun i ↦ x (h i)) (fun i ↦ ind (h i)) fun _ ↦ rfl
    have hpre : {sd : Fin k |
        τ ≤ |relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x|} =
        evalH ⁻¹' {h : Fin m → Fin n |
          τ ≤ |(∑ i : Fin m, ind (h i)) / (Fintype.card (Fin m) : ℝ) -
            (∑ idx : Fin n, ind idx) / (Fintype.card (Fin n) : ℝ)|} := by
      ext sd; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fintype.card_fin, hmean_x, hmean_y]
    rw [hpre, ← PMF.toOuterMeasure_map_apply]
    simpa [Fintype.card_fin] using h1.empirical_mean_chebyshev h2 (by simpa using hm) ind hind hτ
  -- Tail resource transfer from `sub W` to `P` starting at round `1 + j`.
  have htail_qV : ∀ x sd (W : Fin (m + 1)) svAll j sv q,
      (sub W).vQueryFrom (fun _ ↦ true) (fun i ↦ x (evalH sd i)) j sv q →
      P.vQueryFrom (fun _ ↦ true) x (1 + j) (sd, SVPhase.active W sv, svAll) q := by
    intro x sd W svAll j
    induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
    | _ _ ih =>
      intro sv q hq
      rw [(sub W).vQueryFrom_iff] at hq
      refine (P.vQueryFrom_iff (fun _ ↦ true) x (1 + j) _ q).mpr ?_
      by_cases hlt : j < rSub
      · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
        have hltS : j < (sub W).rounds := by rw [hrounds W]; exact hlt
        have hne0 : 1 + j ≠ 0 := by omega
        have hfin : (⟨1 + j - 1, by rw [hrounds W]; omega⟩ : Fin (sub W).rounds) = ⟨j, hltS⟩ := by
          ext; dsimp; omega
        have hvs : P.vSend ⟨1 + j, hltP⟩ (sd, SVPhase.active W sv, svAll) =
            (((sub W).vSend ⟨j, hltS⟩ sv).mapOracle (evalH sd) (fun _ b ↦ b)).andThen
              fun res ↦ .ret (res.1, sd, SVPhase.active W res.2, svAll) := by
          dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte, hfin]
        simp only [hltS, ↓reduceDIte] at hq
        simp only [hltP, ↓reduceDIte, hvs]
        refine OracleProg.queryBudget_andThen
          ((OracleProg.queryBudget_mapOracle (evalH sd) (fun _ b ↦ b) x (fun _ ↦ true) hq).mono
            le_rfl fun resV r₁ r₂ hr h12 mp ↦ ?_)
        have hvr : P.vRecv ⟨1 + j, hltP⟩ (sd, SVPhase.active W resV.2, svAll) mp =
            (sd, SVPhase.active W ((sub W).vRecv ⟨j, hltS⟩ resV.2 mp), svAll) := by
          dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte, hfin]
        have hstep := P.vQueryFrom_mono (fun _ ↦ true) x _ _
          (ih (rSub - (j + 1)) (by omega) (j + 1) rfl _ r₁ (hr mp)) h12
        rw [show 1 + (j + 1) = 1 + j + 1 by omega] at hstep
        simpa only [OracleProg.queryBudget_ret, hvr] using hstep
      · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
        have hgeS : ¬ (j < (sub W).rounds) := by rw [hrounds W]; exact hlt
        simp only [hgeS, ↓reduceDIte] at hq
        simp only [hgeP, ↓reduceDIte]
        exact OracleProg.queryBudget_mapOracle (evalH sd) (fun _ b ↦ b) x (fun _ ↦ true) hq
  have hrej_qV : ∀ x sd ph svAll idx q, (∀ W sv, ph ≠ SVPhase.active W sv) → 0 < idx →
      P.vQueryFrom (fun _ ↦ true) x idx (sd, ph, svAll) q := by
    intro x sd ph svAll idx q hph
    induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro hpos
      refine (P.vQueryFrom_iff (fun _ ↦ true) x idx _ q).mpr ?_
      by_cases hlt : idx < P.rounds
      · have hne0 : idx ≠ 0 := by omega
        simp only [hlt, ↓reduceDIte]; dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte]
        cases ph with
        | active W sv => exact absurd rfl (hph W sv)
        | init =>
          exact fun _ ↦ ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) rfl (by omega)
        | reject =>
          exact fun _ ↦ ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) rfl (by omega)
      · simp only [hlt, ↓reduceDIte]; dsimp only [P, sampleAndVerify]
        cases ph with
        | active W sv => exact absurd rfl (hph W sv)
        | init => trivial
        | reject => trivial
  have htail_sV : ∀ x sd (W : Fin (m + 1)) svAll j sv s,
      (sub W).vSampleFrom (fun i ↦ x (evalH sd i)) j sv s →
      P.vSampleFrom x (1 + j) (sd, SVPhase.active W sv, svAll) s := by
    intro x sd W svAll j
    induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
    | _ _ ih =>
      intro sv s hs
      rw [(sub W).vSampleFrom_iff] at hs
      refine (P.vSampleFrom_iff x (1 + j) _ s).mpr ?_
      by_cases hlt : j < rSub
      · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
        have hltS : j < (sub W).rounds := by rw [hrounds W]; exact hlt
        have hne0 : 1 + j ≠ 0 := by omega
        have hfin : (⟨1 + j - 1, by rw [hrounds W]; omega⟩ : Fin (sub W).rounds) = ⟨j, hltS⟩ := by
          ext; dsimp; omega
        have hvs : P.vSend ⟨1 + j, hltP⟩ (sd, SVPhase.active W sv, svAll) =
            (((sub W).vSend ⟨j, hltS⟩ sv).mapOracle (evalH sd) (fun _ b ↦ b)).andThen
              fun res ↦ .ret (res.1, sd, SVPhase.active W res.2, svAll) := by
          dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte, hfin]
        simp only [hltS, ↓reduceDIte] at hs
        simp only [hltP, ↓reduceDIte, hvs]
        refine OracleProg.sampleBudget_andThen
          ((OracleProg.sampleBudget_mapOracle (evalH sd) (fun _ b ↦ b) x hs).mono le_rfl
            fun resV r₁ r₂ hr h12 mp ↦ ?_)
        have hvr : P.vRecv ⟨1 + j, hltP⟩ (sd, SVPhase.active W resV.2, svAll) mp =
            (sd, SVPhase.active W ((sub W).vRecv ⟨j, hltS⟩ resV.2 mp), svAll) := by
          dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte, hfin]
        have hstep := P.vSampleFrom_mono x _ _
          (ih (rSub - (j + 1)) (by omega) (j + 1) rfl _ r₁ (hr mp)) h12
        rw [show 1 + (j + 1) = 1 + j + 1 by omega] at hstep
        simpa only [OracleProg.sampleBudget_ret, hvr] using hstep
      · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
        have hgeS : ¬ (j < (sub W).rounds) := by rw [hrounds W]; exact hlt
        simp only [hgeS, ↓reduceDIte] at hs
        simp only [hgeP, ↓reduceDIte]
        exact OracleProg.sampleBudget_mapOracle (evalH sd) (fun _ b ↦ b) x hs
  have hrej_sV : ∀ x sd ph svAll idx, (∀ W sv, ph ≠ SVPhase.active W sv) → 0 < idx →
      P.vSampleFrom x idx (sd, ph, svAll) 0 := by
    intro x sd ph svAll idx hph
    induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx with
    | _ _ ih =>
      intro hpos
      refine (P.vSampleFrom_iff x idx _ 0).mpr ?_
      by_cases hlt : idx < P.rounds
      · have hne0 : idx ≠ 0 := by omega
        simp only [hlt, ↓reduceDIte]; dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte]
        cases ph with
        | active W sv => exact absurd rfl (hph W sv)
        | init =>
          exact fun _ ↦ ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) rfl (by omega)
        | reject =>
          exact fun _ ↦ ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) rfl (by omega)
      · simp only [hlt, ↓reduceDIte]; dsimp only [P, sampleAndVerify]
        cases ph with
        | active W sv => exact absurd rfl (hph W sv)
        | init => trivial
        | reject => trivial
  -- From round `1` onward, honest prover uses `fromCache` and makes ZERO new oracle queries!
  have htail_pQ : ∀ x idx st sp (seen : Finset (Fin n)), 0 < idx → #seen ≤ min m n →
      P.pDistinctFrom x x (min m n) idx st sp seen := by
    intro x idx st sp seen hpos hcard
    induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx st sp with
    | _ _ ih =>
      refine (P.pDistinctFrom_iff x x (min m n) idx st sp seen).mpr ?_
      by_cases hlt : idx < P.rounds
      · have hne0 : idx ≠ 0 := by omega
        simp only [hlt, ↓reduceDIte]
        refine OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_
        dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte]
        cases sp.1 with
        | none =>
          exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ (by omega) rfl
        | some wy =>
          refine OracleProg.distinctQueryPost_andThen
            (OracleProg.distinctQueryPost_fromCache wy.2 x seen
              (OracleProg.forallOutcomes_true wy.2 _ fun resP ↦ ?_))
          exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ (by omega) rfl
      · simp only [hlt, ↓reduceDIte]; exact hcard
  have htail_pQF : ∀ x idx st sp rem, 0 < idx →
      P.pQueryFilteredFrom (fun _ ↦ true) x x idx st sp rem := by
    intro x idx st sp rem
    induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx st sp with
    | _ _ ih =>
      intro hpos
      refine (P.pQueryFilteredFrom_iff (fun _ ↦ true) x x idx st sp rem).mpr ?_
      by_cases hlt : idx < P.rounds
      · have hne0 : idx ≠ 0 := by omega
        simp only [hlt, ↓reduceDIte]
        refine OracleProg.forallOutcomes_true _ _ fun resV ↦ ?_
        dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte]
        cases sp.1 with
        | none =>
          exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ rfl (by omega)
        | some wy =>
          refine OracleProg.queryBudget_andThen
            (OracleProg.queryBudget_fromCache (fun _ ↦ true) wy.2 x rem
              (OracleProg.forallOutcomes_true wy.2 _ fun resP ↦ ?_))
          exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) _ _ rfl (by omega)
      · simp only [hlt, ↓reduceDIte]
  have hact_sP : ∀ x sd (W : Fin (m + 1)) svAll j sv spMap s,
      let y : Fin m → Bool := fun i ↦ x (evalH sd i)
      (sub W).pSampleFrom y y j sv (spMap W) s →
      P.pSampleFrom x x (1 + j) (sd, SVPhase.active W sv, svAll) (some (W, y), spMap) s := by
    intro x sd W svAll j
    induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
    | _ _ ih =>
      intro sv spMap s y hs
      rw [(sub W).pSampleFrom_iff] at hs
      refine (P.pSampleFrom_iff x x (1 + j) _ _ s).mpr ?_
      by_cases hlt : j < rSub
      · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
        have hltS : j < (sub W).rounds := by rw [hrounds W]; exact hlt
        have hne0 : 1 + j ≠ 0 := by omega
        have hfin : (⟨1 + j - 1, by rw [hrounds W]; omega⟩ : Fin (sub W).rounds) = ⟨j, hltS⟩ := by
          ext; dsimp; omega
        have hvs : P.vSend ⟨1 + j, hltP⟩ (sd, SVPhase.active W sv, svAll) =
            (((sub W).vSend ⟨j, hltS⟩ sv).mapOracle (evalH sd) (fun _ b ↦ b)).andThen
              fun res ↦ .ret (res.1, sd, SVPhase.active W res.2, svAll) := by
          dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte, hfin]
        simp only [hltS, ↓reduceDIte] at hs
        simp only [hltP, ↓reduceDIte, hvs]
        refine OracleProg.forallOutcomes_andThen
          (OracleProg.forallOutcomes_mapOracle (evalH sd) (fun _ b ↦ b) x
            (OracleProg.forallOutcomes_mono hs fun resV hresV ↦ ?_))
        have hpr : P.pRespond ⟨1 + j, hltP⟩ (some (W, y), spMap) resV.1 =
            (((sub W).pRespond ⟨j, hltS⟩ (spMap W) resV.1).fromCache y).andThen
              fun res ↦ .ret (res.1, some (W, y), Function.update spMap W res.2) := by
          dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte, hfin]
        erw [OracleProg.forallOutcomes_ret, hpr]
        refine OracleProg.sampleBudget_andThen
          ((OracleProg.sampleBudget_fromCache y x hresV).mono le_rfl fun resP r₁ r₂ hr h12 ↦ ?_)
        have hvr : P.vRecv ⟨1 + j, hltP⟩ (sd, SVPhase.active W resV.2, svAll) resP.1 =
            (sd, SVPhase.active W ((sub W).vRecv ⟨j, hltS⟩ resV.2 resP.1), svAll) := by
          dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte, hfin]
        erw [OracleProg.sampleBudget_ret]
        have hstep := P.pSampleFrom_mono x x _ _ _ (ih (rSub - (j + 1)) (by omega) (j + 1) rfl _
          (Function.update spMap W resP.2) r₁ (by simpa only [Function.update_self] using hr)) h12
        rw [show 1 + (j + 1) = 1 + j + 1 by omega] at hstep
        simpa only [hvr] using hstep
      · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
        simp only [hgeP, ↓reduceDIte]
  have hsup_v : ∀ st ∈ P.vInit.support, st.2.1 = SVPhase.init ∧
      st.1 ∈ ν.support ∧ ∀ W, st.2.2 W ∈ (sub W).vInit.support := by
    intro st hst
    erw [PMF.mem_support_bind_iff] at hst
    obtain ⟨sd, hsd, hst⟩ := hst
    erw [PMF.mem_support_map_iff] at hst
    obtain ⟨svAll, hsvAll, rfl⟩ := hst
    exact ⟨rfl, hsd, (depFinPMF_map_and_support _).2 svAll hsvAll⟩
  have hsup_p : ∀ sp ∈ P.pInit.support, sp.1 = none ∧
      ∀ W, sp.2 W ∈ (sub W).pInit.support := by
    intro sp hsp
    erw [PMF.mem_support_map_iff] at hsp
    obtain ⟨spAll, hspAll, rfl⟩ := hsp
    exact ⟨rfl, (depFinPMF_map_and_support _).2 spAll hspAll⟩
  have hact_comm : ∀ x sd (W : Fin (m + 1)) svAll j sv spMap b,
      let y : Fin m → Bool := fun i ↦ x (evalH sd i)
      (sub W).commFrom y y j sv (spMap W) b →
      P.commFrom x x (1 + j) (sd, SVPhase.active W sv, svAll) (some (W, y), spMap) b := by
    intro x sd W svAll j
    induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
    | _ _ ih =>
      intro sv spMap b y hc
      rw [(sub W).commFrom_iff] at hc
      refine (P.commFrom_iff x x (1 + j) _ _ b).mpr ?_
      by_cases hlt : j < rSub
      · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
        have hltS : j < (sub W).rounds := by rw [hrounds W]; exact hlt
        have hne0 : 1 + j ≠ 0 := by omega
        have hfin : (⟨1 + j - 1, by rw [hrounds W]; omega⟩ : Fin (sub W).rounds) = ⟨j, hltS⟩ := by
          ext; dsimp; omega
        have hvs : P.vSend ⟨1 + j, hltP⟩ (sd, SVPhase.active W sv, svAll) =
            (((sub W).vSend ⟨j, hltS⟩ sv).mapOracle (evalH sd) (fun _ b ↦ b)).andThen
              fun res ↦ .ret (res.1, sd, SVPhase.active W res.2, svAll) := by
          dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte, hfin]
        simp only [hltS, ↓reduceDIte] at hc
        simp only [hltP, ↓reduceDIte, hvs]
        refine OracleProg.forallOutcomes_andThen
          (OracleProg.forallOutcomes_mapOracle (evalH sd) (fun _ b ↦ b) x
            (OracleProg.forallOutcomes_mono hc fun resV hresV ↦ ?_))
        have hpr : P.pRespond ⟨1 + j, hltP⟩ (some (W, y), spMap) resV.1 =
            (((sub W).pRespond ⟨j, hltS⟩ (spMap W) resV.1).fromCache y).andThen
              fun res ↦ .ret (res.1, some (W, y), Function.update spMap W res.2) := by
          dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte, hfin]
        erw [OracleProg.forallOutcomes_ret, hpr]
        refine OracleProg.forallOutcomes_andThen
          (OracleProg.forallOutcomes_fromCache y x
            (OracleProg.forallOutcomes_mono hresV fun resP hresP ↦ ⟨hresP.1, ?_⟩))
        have hvr : P.vRecv ⟨1 + j, hltP⟩ (sd, SVPhase.active W resV.2, svAll) resP.1 =
            (sd, SVPhase.active W ((sub W).vRecv ⟨j, hltS⟩ resV.2 resP.1), svAll) := by
          dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte, hfin]
        rw [hvr, show 1 + j + 1 = 1 + (j + 1) by omega]
        exact ih (rSub - (j + 1)) (by omega) (j + 1) rfl _
          (Function.update spMap W resP.2) _ (by simpa only [Function.update_self] using hresP.2)
      · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
        simp only [hgeP, ↓reduceDIte]
  refine ⟨⟨hεc, hε, hεf, fun x hclose ↦ ?_, fun x hfar C ↦ ?_⟩, rfl,
    fun x st hst ↦ ?_, fun x st hst ↦ ?_, fun x st hst sp hsp ↦ ?_,
    fun x st hst sp hsp ↦ ?_, fun x st hst sp hsp ↦ ?_, fun x st hst sp hsp ↦ ?_⟩
  · -- Completeness: `honestAcceptProb x x unitPMF ≥ 1 - (δ + δ_c)`.
    have hrun_eq : P.runAgainst x unitPMF (P.honestStrategy x unitPMF) =
        ν.bind fun sd ↦
          let y : Fin m → Bool := fun i ↦ x (evalH sd i)
          let W : Fin (m + 1) :=
            ⟨absHammingWeight y, Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
          if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
            (sub W).runAgainst y unitPMF ((sub W).honestStrategy y unitPMF)
          else
            PMF.pure false := by
      change ((ν.bind fun sd ↦
          (depFinPMF fun W ↦ (sub W).vInit).map fun svAll ↦ (sd, SVPhase.init, svAll)).bind
        fun sv₀ ↦ ((depFinPMF fun W ↦ (sub W).pInit).map fun spAll ↦ (none, spAll)).bind
          fun sp₀ ↦ P.runFrom x unitPMF (P.honestStrategy x unitPMF) 0 sv₀ sp₀) = _
      rw [PMF.bind_bind]
      refine pmf_bind_congr _ fun sd _ ↦ ?_
      rw [PMF.bind_map]; dsimp only [Function.comp_def]
      simp_rw [PMF.bind_map]; dsimp only [Function.comp_def]
      have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
      have hbody : ∀ (svAll : ∀ W, (sub W).VState) (spAll : ∀ W, (sub W).PState),
          P.runFrom x unitPMF (P.honestStrategy x unitPMF) 0
              (sd, SVPhase.init, svAll) (none, spAll) =
            let y : Fin m → Bool := fun i ↦ x (evalH sd i)
            let W : Fin (m + 1) := ⟨absHammingWeight y,
              Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
            if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
              (sub W).runFrom y unitPMF ((sub W).honestStrategy y unitPMF) 0 (svAll W) (spAll W)
            else PMF.pure false := by
        intro svAll spAll
        refine (P.runFrom_honest_lt x x unitPMF h0lt _ _).trans ?_
        dsimp only [P, sampleAndVerify, g]
        simp only [↓reduceDIte, OracleProg.eval_ret, PMF.pure_bind, decodeFin_encodeFin,
          OracleProg.eval_andThen, (queryVecDedup_spec x unitPMF (evalH sd)).1]
        let y : Fin m → Bool := fun i ↦ x (evalH sd i)
        let W : Fin (m + 1) := ⟨absHammingWeight y,
          Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
        by_cases hpass : |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4
        · have hpass' : |((absHammingWeight y : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤
              ε_c + g / 4 := hpass
          dsimp only [y] at hpass'
          simp only [show toleranceGap ε_c ε_f = g from rfl, hpass', ↓reduceIte]
          exact sampleAndVerify_tail_honest ν evalH rSub sub hrounds x sd W (svAll W) svAll spAll
        · have hpass' : ¬ (|((absHammingWeight y : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤
              ε_c + g / 4) := hpass
          dsimp only [y] at hpass'
          simp only [show toleranceGap ε_c ε_f = g from rfl, hpass', ↓reduceIte]
          have hbind_false : ∀ {α : Type} (μ : PMF α),
              (μ.bind fun _ ↦ PMF.pure false) = PMF.pure false := fun μ ↦ by
            ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
          have hrej : ∀ idx (sp : (P.honestStrategy x unitPMF).State), 0 < idx →
              P.runFrom x unitPMF (P.honestStrategy x unitPMF) idx
                (sd, SVPhase.reject, svAll) sp = PMF.pure false := by
            intro idx sp hpos
            induction hrem : (1 + rSub) - idx using Nat.strong_induction_on
              generalizing idx sp with
            | _ _ ih =>
              by_cases hlt : idx < P.rounds
              · have hne0 : idx ≠ 0 := by omega
                have hvs' : P.vSend ⟨idx, hlt⟩ (sd, SVPhase.reject, svAll) =
                    .ret ([], (sd, SVPhase.reject, svAll)) := by
                  dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte]
                have hvr' : ∀ mp, P.vRecv ⟨idx, hlt⟩ (sd, SVPhase.reject, svAll) mp =
                    (sd, SVPhase.reject, svAll) := fun mp ↦ by
                  dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte]
                refine (P.runFrom_lt x unitPMF _ hlt _ _).trans ?_
                simp only [hvs', OracleProg.eval_ret, PMF.pure_bind, hvr']
                have hnext : ∀ resP : List Bool × (P.honestStrategy x unitPMF).State,
                    P.runFrom x unitPMF (P.honestStrategy x unitPMF) (idx + 1)
                      (sd, SVPhase.reject, svAll) resP.2 = PMF.pure false := fun resP ↦
                  ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) resP.2 (by omega) rfl
                exact (pmf_bind_congr _ fun resP _ ↦ hnext resP).trans (hbind_false _)
              · exact (P.runFrom_ge x unitPMF _ hlt _ _).trans rfl
          exact hrej 1 _ Nat.one_pos
      simp_rw [hbody]
      let y : Fin m → Bool := fun i ↦ x (evalH sd i)
      let W : Fin (m + 1) := ⟨absHammingWeight y,
        Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
      by_cases hpass : |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4
      · simp only [W, y, hpass, ↓reduceIte]
        have hmargV := (depFinPMF_map_and_support (fun W' ↦ (sub W').vInit)).1 W
        have hmargP := (depFinPMF_map_and_support (fun W' ↦ (sub W').pInit)).1 W
        change _ = (sub W).vInit.bind fun sv ↦ (sub W).pInit.bind fun sc ↦
          (sub W).runFrom y unitPMF ((sub W).honestStrategy y unitPMF) 0 sv sc
        rw [← hmargV, ← hmargP, PMF.bind_map]
        exact pmf_bind_congr _ fun svAll _ ↦ (PMF.bind_map _ _ _).symm
      · simp only [W, y, hpass, ↓reduceIte]
        have hbind_false : ∀ {α : Type} (μ : PMF α),
            (μ.bind fun _ ↦ PMF.pure false) = PMF.pure false := fun μ ↦ by
          ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
        exact (pmf_bind_congr _ fun _ _ ↦ hbind_false _).trans (hbind_false _)
    change 1 - (δ + δ_c) ≤ ((P.runAgainst x unitPMF (P.honestStrategy x unitPMF)) true).toReal
    rw [hrun_eq, pmf_bool_true_eq_outerMeasure]
    let bad : Set (Fin k) :=
      {sd | g / 4 ≤ |relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x|}
    have hbad_le : (ν.toOuterMeasure bad).toReal ≤ δ := by
      refine (hcheb x (by positivity)).trans ?_
      have heq : 1 / (4 * (m : ℝ) * (g / 4) ^ 2) = 4 / (m : ℝ) / g ^ 2 := by field_simp
      rwa [heq]
    have hgood_ge : ∀ sd, sd ∉ bad →
        1 - δ_c ≤
          (((let y : Fin m → Bool := fun i ↦ x (evalH sd i)
             let W : Fin (m + 1) := ⟨absHammingWeight y,
               Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
             if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
               (sub W).runAgainst y unitPMF ((sub W).honestStrategy y unitPMF)
             else PMF.pure false).toOuterMeasure {true}).toReal) := by
      intro sd hsd
      simp only [bad, Set.mem_ofPred_eq, not_le] at hsd
      have hpass : |relHammingWeight (fun i ↦ x (evalH sd i)) - (σ : ℝ) / (n : ℝ)| ≤
          ε_c + g / 4 := by
        have htri : |relHammingWeight (fun i ↦ x (evalH sd i)) - (σ : ℝ) / (n : ℝ)| ≤
            |relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x| +
              |relHammingWeight x - (σ : ℝ) / (n : ℝ)| := by
          have : relHammingWeight (fun i ↦ x (evalH sd i)) - (σ : ℝ) / (n : ℝ) =
              (relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x) +
                (relHammingWeight x - (σ : ℝ) / (n : ℝ)) := by ring
          rw [this]; exact abs_add_le _ _
        have hcx : |relHammingWeight x - (σ : ℝ) / (n : ℝ)| ≤ ε_c := by
          have hc' : stringPropDist x (hammingWeightSet n σ) ≤ ε_c := hclose
          rwa [stringPropDist_hammingWeightSet hn hσ x, hwDist_le_iff] at hc'
        linarith
      rw [relHammingWeight_of_absHammingWeight rfl] at hpass
      dsimp only
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd hpass hn, ← pmf_bool_true_eq_outerMeasure]
      exact hsub_comp _ _ rfl
    -- Lower bound `(ν.bind F) {true} ≥ (1 - δ_c) * (1 - ν bad) ≥ 1 - δ - δ_c`.
    by_cases h1dc : 0 ≤ 1 - δ_c
    · classical
      let F : Fin k → PMF Bool := fun sd ↦
        let y : Fin m → Bool := fun i ↦ x (evalH sd i)
        let W : Fin (m + 1) := ⟨absHammingWeight y,
          Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
        if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
          (sub W).runAgainst y unitPMF ((sub W).honestStrategy y unitPMF)
        else PMF.pure false
      change 1 - (δ + δ_c) ≤ ((ν.bind F).toOuterMeasure {true}).toReal
      have hcompl := pmf_bind_prob_le_split ν (fun sd ↦ (F sd).map Bool.not) badᶜ {true} hδc
        fun sd _ hsd ↦ by
          rw [PMF.toOuterMeasure_map_apply]
          have hpre : Bool.not ⁻¹' ({true} : Set Bool) = ({true} : Set Bool)ᶜ := by
            ext b; cases b <;> simp
          rw [hpre, pmf_prob_compl]
          linarith [hgood_ge sd hsd]
      rw [compl_compl] at hcompl
      have hnot_eq : ((ν.bind fun sd ↦ (F sd).map Bool.not).toOuterMeasure {true}).toReal =
          1 - ((ν.bind F).toOuterMeasure {true}).toReal := by
        rw [← PMF.map_bind, PMF.toOuterMeasure_map_apply]
        have hpre : Bool.not ⁻¹' ({true} : Set Bool) = ({true} : Set Bool)ᶜ := by
          ext b; cases b <;> simp
        rw [hpre, pmf_prob_compl]
      linarith
    · exact (by linarith : 1 - (δ + δ_c) ≤ 0).trans ENNReal.toReal_nonneg
  · -- Soundness: `acceptProbAgainst x unitPMF C ≤ δ / 4 + δ_s` for every cheating prover `C`.
    have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
    have hcomm_init : P.runAgainst x unitPMF C =
        ν.bind fun sd ↦ C.init.bind fun sc₀ ↦
          (C.respond ⟨0, h0lt⟩ sc₀ (encodeFin sd)).bind fun resP ↦
            match decodeFin (m + 1) resP.1 with
            | none => PMF.pure false
            | some W =>
              if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
                (depFinPMF fun W' ↦ (sub W').vInit).bind fun svAll ↦
                  P.runFrom x unitPMF C 1 (sd, SVPhase.active W (svAll W), svAll) resP.2
              else PMF.pure false := by
      have hrej : ∀ sd svAll idx sc, 0 < idx →
          P.runFrom x unitPMF C idx (sd, SVPhase.reject, svAll) sc = PMF.pure false := by
        intro sd svAll idx sc hpos
        induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx sc with
        | _ _ ih =>
          by_cases hlt : idx < P.rounds
          · have hne0 : idx ≠ 0 := by omega
            refine (P.runFrom_lt x unitPMF C hlt _ _).trans ?_
            dsimp only [P, sampleAndVerify]
            simp only [hne0, ↓reduceDIte, OracleProg.eval_ret, PMF.pure_bind]
            refine (pmf_bind_congr _ fun res _ ↦
              ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) res.2 (by omega) rfl).trans ?_
            ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          · exact (P.runFrom_ge x unitPMF C hlt _ _).trans rfl
      change ((ν.bind fun sd ↦
          (depFinPMF fun W ↦ (sub W).vInit).map fun svAll ↦ (sd, SVPhase.init, svAll)).bind
        fun sv₀ ↦ C.init.bind fun sc₀ ↦ P.runFrom x unitPMF C 0 sv₀ sc₀) = _
      rw [PMF.bind_bind]
      refine pmf_bind_congr _ fun sd _ ↦ ?_
      rw [PMF.bind_map]; dsimp only [Function.comp_def]; rw [PMF.bind_comm]
      refine pmf_bind_congr _ fun sc₀ _ ↦ ?_
      have hstep0 : ∀ svAll : ∀ W', (sub W').VState,
          P.runFrom x unitPMF C 0 (sd, SVPhase.init, svAll) sc₀ =
            (C.respond ⟨0, h0lt⟩ sc₀ (encodeFin sd)).bind fun resP ↦
              match decodeFin (m + 1) resP.1 with
              | none => PMF.pure false
              | some W =>
                if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
                  P.runFrom x unitPMF C 1 (sd, SVPhase.active W (svAll W), svAll) resP.2
                else PMF.pure false := by
        intro svAll
        refine (P.runFrom_lt x unitPMF C h0lt _ _).trans ?_
        dsimp only [P, sampleAndVerify, g]
        simp only [↓reduceDIte, OracleProg.eval_ret, PMF.pure_bind]
        refine pmf_bind_congr _ fun resP _ ↦ ?_
        cases decodeFin (m + 1) resP.1 with
        | none => exact hrej sd svAll 1 resP.2 Nat.one_pos
        | some W =>
          dsimp only; split_ifs
          · rfl
          · exact hrej sd svAll 1 resP.2 Nat.one_pos
      simp_rw [hstep0]
      rw [PMF.bind_comm]
      refine pmf_bind_congr _ fun resP _ ↦ ?_
      cases decodeFin (m + 1) resP.1 with
      | none =>
        dsimp only; ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      | some W =>
        dsimp only; split_ifs
        · rfl
        · ext b; rw [PMF.bind_apply, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    -- Also note `runFrom 1 (sd, .active W sv₀, svAll)` never reads `svAll`!
    have hno_svAll : ∀ sd (W : Fin (m + 1)) svAll₁ svAll₂ j sv sc,
        P.runFrom x unitPMF C (1 + j) (sd, SVPhase.active W sv, svAll₁) sc =
          P.runFrom x unitPMF C (1 + j) (sd, SVPhase.active W sv, svAll₂) sc := by
      intro sd W svAll₁ svAll₂ j
      induction hrem : rSub - j using Nat.strong_induction_on generalizing j with
      | _ _ ih =>
        intro sv sc
        by_cases hlt : j < rSub
        · have hltP : 1 + j < P.rounds := by change 1 + j < 1 + rSub; omega
          have hne0 : 1 + j ≠ 0 := by omega
          refine (P.runFrom_lt x unitPMF C hltP _ _).trans
            (Eq.trans ?_ (P.runFrom_lt x unitPMF C hltP _ _).symm)
          dsimp only [P, sampleAndVerify]
          simp only [hne0, ↓reduceDIte, OracleProg.eval_andThen, PMF.bind_bind,
            OracleProg.eval_ret, PMF.pure_bind]
          refine pmf_bind_congr _ fun resV _ ↦ pmf_bind_congr _ fun resP _ ↦ ?_
          have hnext := ih (rSub - (j + 1)) (by omega) (j + 1) rfl
            ((sub W).vRecv ⟨1 + j - 1, by rw [hrounds W]; omega⟩ resV.2 resP.1) resP.2
          rw [show 1 + (j + 1) = 1 + j + 1 by omega] at hnext
          exact hnext
        · have hgeP : ¬ (1 + j < P.rounds) := by change ¬ (1 + j < 1 + rSub); omega
          exact (P.runFrom_ge x unitPMF C hgeP _ _).trans
            (P.runFrom_ge x unitPMF C hgeP (sd, SVPhase.active W sv, svAll₂) sc).symm
    change ((P.runAgainst x unitPMF C) true).toReal ≤ δ / 4 + δ_s
    rw [hcomm_init, pmf_bool_true_eq_outerMeasure]
    let bad : Set (Fin k) :=
      {sd | g / 2 ≤ |relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x|}
    have hbad_le : (ν.toOuterMeasure bad).toReal ≤ δ / 4 := by
      refine (hcheb x (by positivity)).trans ?_
      have heq : 1 / (4 * (m : ℝ) * (g / 2) ^ 2) = (4 / (m : ℝ) / g ^ 2) / 4 := by
        field_simp; ring
      rw [heq]; linarith
    refine (pmf_bind_prob_le_split ν _ badᶜ {true} hδs fun sd _ hsd ↦ ?_).trans
      (by rw [compl_compl]; linarith)
    simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hsd
    refine pmf_bind_prob_le C.init _ {true} hδs fun sc₀ _ ↦
      pmf_bind_prob_le _ _ {true} hδs fun resP _ ↦ ?_
    cases decodeFin (m + 1) resP.1 with
    | none => simp [hδs]
    | some W =>
      dsimp only
      split_ifs with hpass
      · have hdist_gt : g / 4 <
            hwDist (fun i ↦ x (evalH sd i)) ((W.1 : ℝ) / (m : ℝ)) := by
          have hf' : ε_f < stringPropDist x (hammingWeightSet n σ) := hfar
          rw [stringPropDist_hammingWeightSet hn hσ x, lt_hwDist_iff] at hf'
          rw [lt_hwDist_iff]
          have htri : |relHammingWeight x - (σ : ℝ) / (n : ℝ)| ≤
              |relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x| +
                |relHammingWeight (fun i ↦ x (evalH sd i)) - (W.1 : ℝ) / (m : ℝ)| +
                |(W.1 : ℝ) / (m : ℝ) - (σ : ℝ) / (n : ℝ)| := by
            have h1 : relHammingWeight x - (σ : ℝ) / (n : ℝ) =
                -(relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x) +
                  (relHammingWeight (fun i ↦ x (evalH sd i)) - (W.1 : ℝ) / (m : ℝ)) +
                  ((W.1 : ℝ) / (m : ℝ) - (σ : ℝ) / (n : ℝ)) := by ring
            rw [h1]
            have ha := abs_add_le
              (-(relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x) +
                (relHammingWeight (fun i ↦ x (evalH sd i)) - (W.1 : ℝ) / (m : ℝ)))
              ((W.1 : ℝ) / (m : ℝ) - (σ : ℝ) / (n : ℝ))
            have hb := abs_add_le
              (-(relHammingWeight (fun i ↦ x (evalH sd i)) - relHammingWeight x))
              (relHammingWeight (fun i ↦ x (evalH sd i)) - (W.1 : ℝ) / (m : ℝ))
            rw [abs_neg] at hb; linarith
          have hgf : ε_f - ε_c = g := rfl
          linarith
        obtain ⟨svAll₀, _⟩ := (depFinPMF fun W' ↦ (sub W').vInit).support_nonempty
        have hrew : ((depFinPMF fun W' ↦ (sub W').vInit).bind fun svAll ↦
            P.runFrom x unitPMF C 1 (sd, SVPhase.active W (svAll W), svAll) resP.2) =
            (sub W).vInit.bind fun sv₀ ↦
              P.runFrom x unitPMF C 1 (sd, SVPhase.active W sv₀, svAll₀) resP.2 := by
          have hm1 : ∀ svAll,
              P.runFrom x unitPMF C 1 (sd, SVPhase.active W (svAll W), svAll) resP.2 =
                P.runFrom x unitPMF C 1 (sd, SVPhase.active W (svAll W), svAll₀) resP.2 :=
            fun svAll ↦ hno_svAll sd W svAll svAll₀ 0 (svAll W) resP.2
          simp_rw [hm1]
          rw [← (depFinPMF_map_and_support (fun W' ↦ (sub W').vInit)).1 W, PMF.bind_map]
          rfl
        rw [hrew, sampleAndVerify_tail_sound ν evalH rSub sub hrounds x sd W svAll₀ C resP.2,
          ← pmf_bool_true_eq_outerMeasure]
        exact hsub_sound W _ hdist_gt _
      · simp [hδs]
  · -- Verifier query complexity ≤ qV.
    obtain ⟨hph, _, hsvAll⟩ := hsup_v st hst
    rcases st with ⟨sd, ph, svAll⟩; dsimp only at hph hsvAll; subst hph
    refine (P.vQueryFrom_iff (fun _ ↦ true) x 0 _ qV).mpr ?_
    have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
    have hvs0 : P.vSend ⟨0, h0lt⟩ (sd, SVPhase.init, svAll) =
        .ret (encodeFin sd, (sd, SVPhase.init, svAll)) := rfl
    simp only [h0lt, ↓reduceDIte, hvs0, OracleProg.queryBudget_ret]
    intro mp
    have hvr0 : P.vRecv ⟨0, h0lt⟩ (sd, SVPhase.init, svAll) mp =
        match decodeFin (m + 1) mp with
        | none => (sd, SVPhase.reject, svAll)
        | some W =>
          if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
            (sd, SVPhase.active W (svAll W), svAll)
          else (sd, SVPhase.reject, svAll) := rfl
    rw [hvr0]
    cases decodeFin (m + 1) mp with
    | none => exact hrej_qV x sd .reject svAll 1 qV (fun _ _ h ↦ by cases h) Nat.one_pos
    | some W =>
      by_cases hc : |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4
      · simp only [hc, ↓reduceIte]
        exact htail_qV x sd W svAll 0 (svAll W) qV (hsub_qV W _ (svAll W) (hsvAll W))
      · simp only [hc, ↓reduceIte]
        exact hrej_qV x sd .reject svAll 1 qV (fun _ _ h ↦ by cases h) Nat.one_pos
  · -- Verifier sample complexity ≤ 0.
    obtain ⟨hph, _, hsvAll⟩ := hsup_v st hst
    rcases st with ⟨sd, ph, svAll⟩; dsimp only at hph hsvAll; subst hph
    refine (P.vSampleFrom_iff x 0 _ 0).mpr ?_
    have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
    have hvs0 : P.vSend ⟨0, h0lt⟩ (sd, SVPhase.init, svAll) =
        .ret (encodeFin sd, (sd, SVPhase.init, svAll)) := rfl
    simp only [h0lt, ↓reduceDIte, hvs0, OracleProg.sampleBudget_ret]
    intro mp
    have hvr0 : P.vRecv ⟨0, h0lt⟩ (sd, SVPhase.init, svAll) mp =
        match decodeFin (m + 1) mp with
        | none => (sd, SVPhase.reject, svAll)
        | some W =>
          if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
            (sd, SVPhase.active W (svAll W), svAll)
          else (sd, SVPhase.reject, svAll) := rfl
    rw [hvr0]
    cases decodeFin (m + 1) mp with
    | none => exact hrej_sV x sd .reject svAll 1 (fun _ _ h ↦ by cases h) Nat.one_pos
    | some W =>
      by_cases hc : |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4
      · simp only [hc, ↓reduceIte]
        exact htail_sV x sd W svAll 0 (svAll W) 0 (hsub_sV W _ (svAll W) (hsvAll W))
      · simp only [hc, ↓reduceIte]
        exact hrej_sV x sd .reject svAll 1 (fun _ _ h ↦ by cases h) Nat.one_pos
  · -- Honest-prover distinct queries ≤ min m n.
    obtain ⟨hph, _, _⟩ := hsup_v st hst
    obtain ⟨hsp1, _⟩ := hsup_p sp hsp
    rcases st with ⟨sd, ph, svAll⟩; rcases sp with ⟨opt, spAll⟩
    dsimp only at hph hsp1; subst hph; subst hsp1
    refine (P.pDistinctFrom_iff x x (min m n) 0 _ _ ∅).mpr ?_
    have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
    have hvs0 : P.vSend ⟨0, h0lt⟩ (sd, SVPhase.init, svAll) =
        .ret (encodeFin sd, (sd, SVPhase.init, svAll)) := rfl
    have hpr0 : P.pRespond ⟨0, h0lt⟩ (none, spAll) (encodeFin sd) =
        (queryVecDedup (evalH sd)).andThen fun y ↦
          let W : Fin (m + 1) := ⟨absHammingWeight y,
            Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
          .ret (encodeFin W,
            (if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
              some (W, y) else none, spAll)) := by
      dsimp only [P, sampleAndVerify, g]; simp only [↓reduceDIte, decodeFin_encodeFin]
    simp only [h0lt, ↓reduceDIte, hvs0, OracleProg.forallOutcomes_ret, hpr0]
    refine OracleProg.distinctQueryPost_andThen
      ((queryVecDedup_spec x unitPMF (evalH sd)).2.1 ∅ _ ?_)
    erw [OracleProg.distinctQueryPost_ret, empty_union]
    exact htail_pQ x 1 _ _ _ Nat.one_pos
      ((card_image_le_min (evalH sd)).trans (by simp [Fintype.card_fin]))
  · -- Honest-prover filtered queries ≤ m.
    obtain ⟨hph, _, _⟩ := hsup_v st hst
    obtain ⟨hsp1, _⟩ := hsup_p sp hsp
    rcases st with ⟨sd, ph, svAll⟩; rcases sp with ⟨opt, spAll⟩
    dsimp only at hph hsp1; subst hph; subst hsp1
    refine (P.pQueryFilteredFrom_iff (fun _ ↦ true) x x 0 _ _ m).mpr ?_
    have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
    have hvs0 : P.vSend ⟨0, h0lt⟩ (sd, SVPhase.init, svAll) =
        .ret (encodeFin sd, (sd, SVPhase.init, svAll)) := rfl
    have hpr0 : P.pRespond ⟨0, h0lt⟩ (none, spAll) (encodeFin sd) =
        (queryVecDedup (evalH sd)).andThen fun y ↦
          let W : Fin (m + 1) := ⟨absHammingWeight y,
            Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
          .ret (encodeFin W,
            (if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
              some (W, y) else none, spAll)) := by
      dsimp only [P, sampleAndVerify, g]; simp only [↓reduceDIte, decodeFin_encodeFin]
    simp only [h0lt, ↓reduceDIte, hvs0, OracleProg.forallOutcomes_ret, hpr0]
    let cont : (Fin m → Bool) → OracleProg (Fin n) Bool PUnit (List Bool × P.PState) :=
      fun y ↦
        let W : Fin (m + 1) := ⟨absHammingWeight y,
          Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
        .ret (encodeFin W,
          (if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
            some (W, y) else none, spAll))
    refine (OracleProg.queryBudget_andThen (k := cont)
      (post := fun (res : List Bool × P.PState) _ ↦
        ∀ r, P.pQueryFilteredFrom (fun _ ↦ true) x x 1
          (P.vRecv ⟨0, h0lt⟩ (sd, SVPhase.init, svAll) res.1) res.2 r)
      (queryVecDedup_queryBudget (fun _ ↦ true) x (evalH sd) 0 fun _ _ r ↦
        htail_pQF x 1 _ _ r Nat.one_pos)).mono (by omega) (fun _ _ r₂ h _ ↦ h r₂)
  · -- Honest-prover samples ≤ 0.
    obtain ⟨hph, _, hsvAll⟩ := hsup_v st hst
    obtain ⟨hsp1, hspAll⟩ := hsup_p sp hsp
    rcases st with ⟨sd, ph, svAll⟩; rcases sp with ⟨opt, spAll⟩
    dsimp only at hph hsvAll hsp1 hspAll; subst hph; subst hsp1
    refine (P.pSampleFrom_iff x x 0 _ _ 0).mpr ?_
    have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
    have hvs0 : P.vSend ⟨0, h0lt⟩ (sd, SVPhase.init, svAll) =
        .ret (encodeFin sd, (sd, SVPhase.init, svAll)) := rfl
    have hpr0 : P.pRespond ⟨0, h0lt⟩ (none, spAll) (encodeFin sd) =
        (queryVecDedup (evalH sd)).andThen fun y ↦
          let W : Fin (m + 1) := ⟨absHammingWeight y,
            Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
          .ret (encodeFin W,
            (if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
              some (W, y) else none, spAll)) := by
      dsimp only [P, sampleAndVerify, g]; simp only [↓reduceDIte, decodeFin_encodeFin]
    simp only [h0lt, ↓reduceDIte, hvs0, OracleProg.forallOutcomes_ret, hpr0]
    refine OracleProg.sampleBudget_andThen ((queryVecDedup_spec x unitPMF (evalH sd)).2.2.1 0 _ ?_)
    set y : Fin m → Bool := fun i ↦ x (evalH sd i)
    set W : Fin (m + 1) := ⟨absHammingWeight y,
      Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
    have hvr0 : P.vRecv ⟨0, h0lt⟩ (sd, SVPhase.init, svAll) (encodeFin W) =
        if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
          (sd, SVPhase.active W (svAll W), svAll)
        else (sd, SVPhase.reject, svAll) := by
      dsimp only [P, sampleAndVerify, g]; simp only [↓reduceDIte, decodeFin_encodeFin]
    erw [OracleProg.sampleBudget_ret]
    change P.pSampleFrom x x 1 (P.vRecv ⟨0, h0lt⟩ (sd, SVPhase.init, svAll) (encodeFin W))
      (if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
        some (W, y) else none, spAll) 0
    rw [hvr0]
    split_ifs
    · simpa using hact_sP x sd W svAll 0 (svAll W) spAll 0
        (hsub_sP W y (svAll W) (hsvAll W) (spAll W) (hspAll W))
    · have hnone_sP : ∀ idx sp', 0 < idx →
          P.pSampleFrom x x idx (sd, SVPhase.reject, svAll) (none, sp') 0 := by
        intro idx sp'
        induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx with
        | _ _ ih =>
          intro hpos
          refine (P.pSampleFrom_iff x x idx _ _ 0).mpr ?_
          by_cases hlt : idx < P.rounds
          · have hne0 : idx ≠ 0 := by omega
            have hvs' : P.vSend ⟨idx, hlt⟩ (sd, SVPhase.reject, svAll) =
                .ret ([], (sd, SVPhase.reject, svAll)) := by
              dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte]
            have hpr' : P.pRespond ⟨idx, hlt⟩ (none, sp') [] = .ret ([], (none, sp')) := by
              dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte]
            have hvr' : P.vRecv ⟨idx, hlt⟩ (sd, SVPhase.reject, svAll) [] =
                (sd, SVPhase.reject, svAll) := by
              dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte]
            simp only [hlt, ↓reduceDIte, hvs', OracleProg.forallOutcomes_ret, hpr',
              OracleProg.sampleBudget_ret, hvr']
            exact ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) rfl (by omega)
          · simp only [hlt, ↓reduceDIte]
      exact hnone_sP 1 spAll Nat.one_pos
  · -- Total communication ≤ Nat.clog 2 k + Nat.clog 2 (m + 1) + cSub.
    obtain ⟨hph, _, hsvAll⟩ := hsup_v st hst
    obtain ⟨hsp1, hspAll⟩ := hsup_p sp hsp
    rcases st with ⟨sd, ph, svAll⟩; rcases sp with ⟨opt, spAll⟩
    dsimp only at hph hsvAll hsp1 hspAll; subst hph; subst hsp1
    refine (P.commFrom_iff x x 0 _ _ _).mpr ?_
    have h0lt : 0 < P.rounds := by change 0 < 1 + rSub; omega
    have hvs0 : P.vSend ⟨0, h0lt⟩ (sd, SVPhase.init, svAll) =
        .ret (encodeFin sd, (sd, SVPhase.init, svAll)) := rfl
    have hpr0 : P.pRespond ⟨0, h0lt⟩ (none, spAll) (encodeFin sd) =
        (queryVecDedup (evalH sd)).andThen fun y ↦
          let W : Fin (m + 1) := ⟨absHammingWeight y,
            Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
          .ret (encodeFin W,
            (if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
              some (W, y) else none, spAll)) := by
      dsimp only [P, sampleAndVerify, g]; simp only [↓reduceDIte, decodeFin_encodeFin]
    simp only [h0lt, ↓reduceDIte, hvs0, OracleProg.forallOutcomes_ret, hpr0]
    refine OracleProg.forallOutcomes_andThen ((queryVecDedup_spec x unitPMF (evalH sd)).2.2.2 _ ?_)
    set y : Fin m → Bool := fun i ↦ x (evalH sd i)
    set W : Fin (m + 1) := ⟨absHammingWeight y,
      Nat.lt_succ_of_le ((card_le_card (subset_univ _)).trans (by simp))⟩
    have hvr0 : P.vRecv ⟨0, h0lt⟩ (sd, SVPhase.init, svAll) (encodeFin W) =
        if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
          (sd, SVPhase.active W (svAll W), svAll)
        else (sd, SVPhase.reject, svAll) := by
      dsimp only [P, sampleAndVerify, g]; simp only [↓reduceDIte, decodeFin_encodeFin]
    erw [OracleProg.forallOutcomes_ret]
    refine ⟨by simp only [length_encodeFin]; omega, ?_⟩
    simp only [length_encodeFin]
    rw [show Nat.clog 2 k + Nat.clog 2 (m + 1) + cSub -
      (Nat.clog 2 k + Nat.clog 2 (m + 1)) = cSub by omega]
    change P.commFrom x x 1 (P.vRecv ⟨0, h0lt⟩ (sd, SVPhase.init, svAll) (encodeFin W))
      (if |((W.1 : ℝ) / (m : ℝ)) - ((σ : ℝ) / (n : ℝ))| ≤ ε_c + g / 4 then
        some (W, y) else none, spAll) cSub
    rw [hvr0]
    split_ifs
    · simpa using hact_comm x sd W svAll 0 (svAll W) spAll cSub
        (hsub_comm W y (svAll W) (hsvAll W) (spAll W) (hspAll W))
    · have hnone_c : ∀ idx sp' b, 0 < idx →
          P.commFrom x x idx (sd, SVPhase.reject, svAll) (none, sp') b := by
        intro idx sp' b
        induction hrem : (1 + rSub) - idx using Nat.strong_induction_on generalizing idx b with
        | _ _ ih =>
          intro hpos
          refine (P.commFrom_iff x x idx _ _ b).mpr ?_
          by_cases hlt : idx < P.rounds
          · have hne0 : idx ≠ 0 := by omega
            have hvs' : P.vSend ⟨idx, hlt⟩ (sd, SVPhase.reject, svAll) =
                .ret ([], (sd, SVPhase.reject, svAll)) := by
              dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte]
            have hpr' : P.pRespond ⟨idx, hlt⟩ (none, sp') [] = .ret ([], (none, sp')) := by
              dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte]
            have hvr' : P.vRecv ⟨idx, hlt⟩ (sd, SVPhase.reject, svAll) [] =
                (sd, SVPhase.reject, svAll) := by
              dsimp only [P, sampleAndVerify]; simp only [hne0, ↓reduceDIte]
            simp only [hlt, ↓reduceDIte, hvs', OracleProg.forallOutcomes_ret, hpr', hvr',
              List.length_nil, add_zero]
            exact ⟨Nat.zero_le b,
              ih _ (by change idx < 1 + rSub at hlt; omega) (idx + 1) (b - 0) rfl (by omega)⟩
          · simp only [hlt, ↓reduceDIte]
      exact hnone_c 1 spAll cSub Nat.one_pos

/-- **Theorem 3.1 (Standard `(2/3, 1/3)` Tolerant Hamming-Weight IPP Compiler)**
(`\label{thm:dsIPP_hw}`, `hamming_weight.tex:55-72`; informal intro theorem `intro.tex:55`): for any
`0 < n`, `0 ≤ ε_c < ε_f ≤ 1`, `g = ε_f - ε_c`, setting `m = ⌈24 / g²⌉₊` and given any `rSub`-round
exact Hamming-weight IPP family `sub` on length `m` with proximity parameter `g / 4` and
completeness/soundness errors at most `1 / 6`, Sample-And-Verify yields a `(1 + rSub)`-round
`(ε_c, ε_f)`-IPP for `HW_n(σ)` with verifier queries `qV`, honest-prover distinct queries
`min m n ≤ m`, and communication `O(log n + log m) + cSub` bits (`k ≤ m² n² + n`). -/
theorem sampleAndVerify_isHWIPP {n σ : ℕ} (hn : 0 < n) (hσ : σ ≤ n) {ε_c ε_f : ℝ}
    (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1)
    (rSub qV cSub : ℕ)
    (sub : Fin (⌈24 / (toleranceGap ε_c ε_f) ^ 2⌉₊ + 1) →
      OracleProtocol (Fin ⌈24 / (toleranceGap ε_c ε_f) ^ 2⌉₊) Bool
        (Fin ⌈24 / (toleranceGap ε_c ε_f) ^ 2⌉₊) Bool PUnit)
    (hrounds : ∀ W, (sub W).rounds = rSub)
    (hsub_qV : ∀ W y, (sub W).VerifierQueriesAtMost y qV)
    (hsub_sV : ∀ W y, (sub W).VerifierSamplesAtMost y 0)
    (hsub_sP : ∀ W y, (sub W).ProverSamplesAtMost y y 0)
    (hsub_comm : ∀ W y, (sub W).CommBitsAtMost y y cSub)
    (hsub_comp : ∀ W y, absHammingWeight y = W.1 → 5 / 6 ≤ (sub W).honestAcceptProb y y unitPMF)
    (hsub_sound : ∀ W y, toleranceGap ε_c ε_f / 4 < hwDist y ((W.1 : ℝ) /
        (⌈24 / (toleranceGap ε_c ε_f) ^ 2⌉₊ : ℝ)) →
      ∀ C, (sub W).acceptProbAgainst y unitPMF C ≤ 1 / 6) :
    let m := ⌈24 / (toleranceGap ε_c ε_f) ^ 2⌉₊
    ∃ (k : ℕ) (P : OracleProtocol (Fin n) Bool (Fin n) Bool PUnit),
      k ≤ m ^ 2 * n ^ 2 + n ∧
      IsHWIPP n σ ε_c ε_f P ∧
      P.rounds = 1 + rSub ∧
      (∀ x, P.VerifierQueriesAtMost x qV) ∧
      (∀ x, P.VerifierSamplesAtMost x 0) ∧
      (∀ x, P.ProverDistinctQueriesAtMost x x (min m n)) ∧
      (∀ x, P.ProverQueriesFilteredAtMost (fun _ ↦ true) x x m) ∧
      (∀ x, P.ProverSamplesAtMost x x 0) ∧
      (∀ x, P.CommBitsAtMost x x (Nat.clog 2 k + Nat.clog 2 (m + 1) + cSub)) := by
  intro m
  have hg : 0 < toleranceGap ε_c ε_f := toleranceGap_pos hε
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨k, _, ν, evalH, hk_le, h1, h2⟩ :=
    exists_pairwiseIndependentPMF_card_le (Fin m) (Fin n)
  simp only [Fintype.card_fin] at hk_le
  have hm_ge : 4 / ((1 / 6 : ℝ) * (toleranceGap ε_c ε_f) ^ 2) ≤ (m : ℝ) := by
    have : 4 / ((1 / 6 : ℝ) * (toleranceGap ε_c ε_f) ^ 2) =
        24 / (toleranceGap ε_c ε_f) ^ 2 := by ring
    rw [this]; exact Nat.le_ceil _
  obtain ⟨hipp, hr, hqV', hsV', hqP', hqPF', hsP', hc'⟩ :=
    sampleAndVerify_spec hn hm hσ hεc hε hεf (show (0 : ℝ) < 1 / 6 by norm_num)
      (show (0 : ℝ) ≤ 1 / 6 by norm_num) (show (0 : ℝ) ≤ 1 / 6 by norm_num) hm_ge ν evalH h1 h2
      rSub qV cSub sub hrounds hsub_qV hsub_sV hsub_sP hsub_comm
      (fun W y hy ↦ by linarith [hsub_comp W y hy]) hsub_sound
  refine ⟨k, _, hk_le, ⟨hipp.1, hipp.2.1, hipp.2.2.1,
    fun x hx ↦ by linarith [hipp.2.2.2.1 x hx],
    fun x hx C ↦ by linarith [hipp.2.2.2.2 x hx C]⟩, hr, hqV', hsV', hqP', hqPF', hsP', hc'⟩

/-! ### Corollary 3.2: Logarithmic-round dsIPP for Hamming weight -/

/-- **Corollary 3.2 (Logarithmic-Round dsIPP for Hamming Weight)** (`\label{cor:log-round-hw}`,
`hamming_weight.tex:150-154`): for every `0 < n`, `σ : ℕ`, and `0 ≤ ε_c < ε_f ≤ 1` with
`g = ε_f - ε_c`, instantiating `sampleAndVerify` with `exactHWLogIPP` yields an `(ε_c, ε_f)`-IPP
for `HW_n(σ)` with `1 + ⌈log₂ m⌉ = O(log(1 / g))` rounds, verifier queries
`q = ⌈4 ln 6 / g⌉₊ = O(1 / g)`, honest-prover distinct queries `min m n ≤ ⌈24 / g²⌉₊ = O(1 / g²)`,
and communication `O(log n + polylog(1 / g) / g)` bits. -/
theorem logRoundHW_isHWIPP {n σ : ℕ} (hn : 0 < n) (hσ : σ ≤ n) {ε_c ε_f : ℝ}
    (hεc : 0 ≤ ε_c) (hε : ε_c < ε_f) (hεf : ε_f ≤ 1) :
    let g := toleranceGap ε_c ε_f
    let m := ⌈24 / g ^ 2⌉₊
    let q := ⌈4 * Real.log 6 / g⌉₊
    ∃ (k : ℕ) (P : OracleProtocol (Fin n) Bool (Fin n) Bool PUnit),
      k ≤ m ^ 2 * n ^ 2 + n ∧
      IsHWIPP n σ ε_c ε_f P ∧
      P.rounds = 1 + Nat.clog 2 m ∧
      (∀ x, P.VerifierQueriesAtMost x q) ∧
      (∀ x, P.VerifierSamplesAtMost x 0) ∧
      (∀ x, P.ProverDistinctQueriesAtMost x x (min m n)) ∧
      (∀ x, P.ProverQueriesFilteredAtMost (fun _ ↦ true) x x m) ∧
      (∀ x, P.ProverSamplesAtMost x x 0) ∧
      (∀ x, P.CommBitsAtMost x x
        (Nat.clog 2 k + Nat.clog 2 (m + 1) + Nat.clog 2 m * (q + q * Nat.clog 2 (m + 1)))) := by
  intro g m q
  have hg : 0 < g := toleranceGap_pos hε
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hq_ge : ⌈Real.log (1 / (1 / 6 : ℝ)) / (g / 4)⌉₊ ≤ q := by
    have : Real.log (1 / (1 / 6 : ℝ)) / (g / 4) = 4 * Real.log 6 / g := by norm_num; ring
    rw [this]
  exact sampleAndVerify_isHWIPP hn hσ hεc hε hεf (Nat.clog 2 m) q
    (Nat.clog 2 m * (q + q * Nat.clog 2 (m + 1))) (fun W ↦ exactHWLogIPP m W.1 q)
    (fun W ↦ (exactHWLogIPP_spec hm (Nat.lt_succ_iff.mp W.2) q).1)
    (fun W ↦ (exactHWLogIPP_spec hm (Nat.lt_succ_iff.mp W.2) q).2.1)
    (fun W ↦ (exactHWLogIPP_spec hm (Nat.lt_succ_iff.mp W.2) q).2.2.1)
    (fun W ↦ (exactHWLogIPP_spec hm (Nat.lt_succ_iff.mp W.2) q).2.2.2.2.1)
    (fun W ↦ (exactHWLogIPP_spec hm (Nat.lt_succ_iff.mp W.2) q).2.2.2.2.2.1)
    (fun W y hy ↦ by
      rw [(exactHWLogIPP_spec hm (Nat.lt_succ_iff.mp W.2) q).2.2.2.2.2.2.1 y hy]; norm_num)
    (fun W y hfar C ↦ exactHWLogIPP_sound_of_dist_ge hm (Nat.lt_succ_iff.mp W.2)
      (by positivity) (by norm_num) hq_ge hfar.le C)

end Papers.arxiv_2609_32007
