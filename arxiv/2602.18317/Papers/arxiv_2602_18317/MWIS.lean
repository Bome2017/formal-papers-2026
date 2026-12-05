module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Édouard Bonnet, Jadwiga Czyżewska, Tomáš
   Masařík, Marcin Pilipczuk, Paweł Rzążewski, "QPTAS for MWIS and finding large sparse induced
   subgraphs in graphs with few independent long holes", arXiv:2602.18317,
   https://arxiv.org/abs/2602.18317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18317.BranchingFamily

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QPTAS for Maximum Weight Independent Set: Theorem 1 (`thm:mwis`) of `arXiv:2602.18317`

Implements and verifies the recursive quasipolynomial-time approximation scheme (QPTAS) for MWIS
on graphs excluding `s C_t` as an induced minor (`thm:mwis`, `main.tex:349-356, 474-530`), using
Claim 1 (`claim_set_X`) and `modelOfDisjointCycles` / `contractSFoldCycleModel`.

## Main definitions

* `Papers.arxiv_2602_18317.natLog65`: discrete base-`6/5` logarithm governing recursion depth.
* `Papers.arxiv_2602_18317.mwisQPTAS`: step-counted QPTAS for MWIS returning either an induced
  minor model of `s C_t` or a `(1 - ε)`-approximate independent set.

## Main results

* `Papers.arxiv_2602_18317.theorem_mwis`: Theorem 1 (`thm:mwis`) with explicit
  `IsQuasipolyBound` running-time bound under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_18317

open SimpleGraph Cslib.Algorithms.Lean

section MWIS

variable {V : Type*}

/-! ### 1. Discrete Base-`6/5` Logarithm and Heavy-Cover Bounds -/

/-- Discrete base-`6/5` logarithm counting steps of `n ↦ ⌊5n / 6⌋` down to `0`. -/
def natLog65 (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else 1 + natLog65 (5 * n / 6)
termination_by n
decreasing_by omega

/-- `natLog65 0 = 0`. -/
theorem natLog65_zero : natLog65 0 = 0 := by
  rw [natLog65]; simp

/-- Unfolding equation for `natLog65 n` when `0 < n`. -/
theorem natLog65_pos_eq {n : ℕ} (hn : 0 < n) : natLog65 n = 1 + natLog65 (5 * n / 6) := by
  rw [natLog65]; simp [Nat.ne_of_gt hn]

/-- Monotonicity of `natLog65`. -/
theorem natLog65_mono {a b : ℕ} (hab : a ≤ b) : natLog65 a ≤ natLog65 b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    by_cases ha : a = 0
    · subst ha; rw [natLog65_zero]; exact Nat.zero_le _
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha
      have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
      rw [natLog65_pos_eq ha_pos, natLog65_pos_eq hb_pos]
      have hdiv : 5 * a / 6 ≤ 5 * b / 6 := Nat.div_le_div_right (by omega)
      have hrec := ih (5 * b / 6) (by omega) hdiv
      omega

/-- A `5/6`-size drop strictly decreases `natLog65`. -/
theorem natLog65_five_sixths {m n : ℕ} (hn : 0 < n) (h : 6 * m ≤ 5 * n) :
    natLog65 m + 1 ≤ natLog65 n := by
  rw [natLog65_pos_eq hn]
  have hm_le : m ≤ 5 * n / 6 := by omega
  have := natLog65_mono hm_le
  omega

/-- Four steps of `n ↦ ⌊5n/6⌋` at least halve `n`, yielding `natLog65 n ≤ 4 * log₂(n + 2) + 4`. -/
theorem natLog65_le_log2 (n : ℕ) : natLog65 n ≤ 4 * Nat.log 2 (n + 2) + 4 := by
  have hstrong : ∀ m : ℕ, natLog65 m ≤ 4 * Nat.log 2 m + 4 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hsmall : m < 2
      · interval_cases m
        · rw [natLog65_zero]; omega
        · rw [natLog65_pos_eq (by omega)]; simp [natLog65_zero]
      · have h4step : ∀ k : ℕ, natLog65 k ≤ 4 + natLog65 (k / 2) := by
          intro k
          by_cases hk0 : k = 0
          · subst hk0; simp [natLog65_zero]
          · rw [natLog65_pos_eq (by omega)]
            set k₁ := 5 * k / 6
            by_cases hk1 : k₁ = 0
            · rw [hk1, natLog65_zero]; omega
            · rw [natLog65_pos_eq (by omega)]
              set k₂ := 5 * k₁ / 6
              by_cases hk2 : k₂ = 0
              · rw [hk2, natLog65_zero]; omega
              · rw [natLog65_pos_eq (by omega)]
                set k₃ := 5 * k₂ / 6
                by_cases hk3 : k₃ = 0
                · rw [hk3, natLog65_zero]; omega
                · rw [natLog65_pos_eq (by omega)]
                  have hhalf : 5 * k₃ / 6 ≤ k / 2 := by omega
                  have := natLog65_mono hhalf
                  omega
        have h1 := h4step m
        have hrec := ih (m / 2) (by omega)
        have hlog_drop : Nat.log 2 (m / 2) + 1 ≤ Nat.log 2 m := by
          have hlog1 : Nat.log 2 (m / 2) + 1 = Nat.log 2 (m / 2 * 2) :=
            (Nat.log_mul_base (b := 2) (n := m / 2) (by omega) (by omega)).symm
          rw [hlog1]
          exact Nat.log_mono_right (by omega)
        omega
  have hmono : Nat.log 2 n ≤ Nat.log 2 (n + 2) := Nat.log_mono_right (by omega)
  have := hstrong n
  omega

/-! ### 2. Disjoint Non-Adjacent Hole Lists and Model Conversion -/

/-- A list of pairwise disjoint, pairwise non-adjacent long holes (`≥ t`) contained in `S`. -/
def IsDisjointHoleList (G : SimpleGraph V) (t : ℕ) (S : Finset V)
    (holes : List (List V)) : Prop :=
  (∀ H ∈ holes, IsHoleList G t H ∧ ∀ v ∈ H, v ∈ S) ∧
  holes.Pairwise fun H₁ H₂ ↦ ∀ u ∈ H₁, ∀ v ∈ H₂, u ≠ v ∧ ¬ G.Adj u v

/-- Monotonicity of `IsDisjointHoleList` in the ambient vertex set `S`. -/
private lemma IsDisjointHoleList.mono {G : SimpleGraph V} {t : ℕ} {S S' : Finset V}
    {holes : List (List V)} (h : IsDisjointHoleList G t S holes) (hsub : S ⊆ S') :
    IsDisjointHoleList G t S' holes :=
  ⟨fun H hH ↦ ⟨(h.1 H hH).1, fun v hv ↦ hsub ((h.1 H hH).2 v hv)⟩, h.2⟩

/-- Converting `s` pairwise disjoint, pairwise non-adjacent holes of length `≥ max t 4` into an
induced-minor model of `sFoldCycle s t` (`1 ≤ t`). -/
private def modelOfHoleList {s t : ℕ} (ht : 1 ≤ t) (holes : List (List V))
    (hlen_s : holes.length = s) (hlen_t : ∀ r : Fin s, t ≤ (holes[r.val]'(by omega)).length) :
    (Σ _ : Fin s, Fin t) → Set V :=
  modelOfDisjointCycles ht (fun r : Fin s ↦ holes[r.val]'(by omega)) hlen_t

private lemma isInducedMinorModel_modelOfHoleList [Fintype V] {G : SimpleGraph V} {s t t' : ℕ}
    (ht : 1 ≤ t) (htt' : t ≤ t') {holes : List (List V)}
    (hdisj : IsDisjointHoleList G t' Finset.univ holes) (hlen_s : holes.length = s) :
    ∃ hlen_t : ∀ r : Fin s, t ≤ (holes[r.val]'(by omega)).length,
      IsInducedMinorModel (sFoldCycle s t) G (modelOfHoleList ht holes hlen_s hlen_t) := by
  have hlen_t : ∀ r : Fin s, t ≤ (holes[r.val]'(by omega)).length := fun r ↦ by
    have hlt : r.val < holes.length := by have := r.isLt; omega
    have hH := (hdisj.1 _ (List.getElem_mem hlt)).1
    have := (isHoleList_iff.mp hH).2
    omega
  refine ⟨hlen_t, isInducedMinorModel_modelOfDisjointCycles ht
    (fun r : Fin s ↦ holes[r.val]'(by omega)) ?_ hlen_t ?_ ?_⟩
  · intro r
    have hlt : r.val < holes.length := by have := r.isLt; omega
    exact (isHoleList_iff.mp (hdisj.1 _ (List.getElem_mem hlt)).1).1
  · intro r₁ r₂ hne
    have hpw := List.pairwise_iff_getElem.mp hdisj.2
    rw [Set.disjoint_left]
    intro v hv₁ hv₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (hpw r₁.val r₂.val (by omega) (by omega) hlt v hv₁ v hv₂).1 rfl
    · exact (hpw r₂.val r₁.val (by omega) (by omega) hgt v hv₂ v hv₁).1 rfl
  · intro r₁ r₂ hne u hu v hv
    have hpw := List.pairwise_iff_getElem.mp hdisj.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact (hpw r₁.val r₂.val (by omega) (by omega) hlt u hu v hv).2
    · exact fun hadj ↦ (hpw r₂.val r₁.val (by omega) (by omega) hgt v hv u hu).2 hadj.symm

/-! ### 3. Recursive Step-Counted MWIS QPTAS -/

/-- Auxiliary component loop inside a single `(X_sub, J_sub)` branch of `mwisRec`. -/
private noncomputable def mwisCompsLoop [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) (t' : ℕ) (S : Finset V) (s' : ℕ)
    (recCall : Finset V → ℕ → TimeM ℕ (Sum (List (List V)) (Finset V))) :
    List (Finset ↥(S : Set V)) → Finset V → TimeM ℕ (Sum (List (List V)) (Finset V))
  | [], acc => ⟨Sum.inr acc, 1⟩
  | D_sub :: rest, acc =>
    let D : Finset V := D_sub.image Subtype.val
    charge 1 <|
      if 6 * D_sub.card ≤ 5 * S.card then
        seqM (recCall D (s' + 1)) fun res ↦
          match res with
          | Sum.inl holes => ⟨Sum.inl holes, 0⟩
          | Sum.inr I_D => mwisCompsLoop rep t' S s' recCall rest (acc ∪ I_D)
      else
        seqM (recCall D s') fun res ↦
          match res with
          | Sum.inl holes =>
            let outside : Finset V := S \ closedNbhdFinset G D
            charge (Fintype.card V * Fintype.card V + 1) <|
              seqM (rep.induceFinset outside) fun repOut ↦
                seqM (findShortestLongHole repOut t') fun optH ↦
                  match optH with
                  | some H₀ => ⟨Sum.inl ((H₀.map Subtype.val) :: holes), 0⟩
                  | none => ⟨Sum.inr ∅, 0⟩
          | Sum.inr I_D => mwisCompsLoop rep t' S s' recCall rest (acc ∪ I_D)

/-- Auxiliary family loop scanning `(X_sub, J_sub) ∈ fam` and keeping the best independent set
(or returning immediately upon finding `s' + 1` disjoint non-adjacent long holes). -/
private noncomputable def mwisFamLoop [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) (w : V → ℝ) (t' : ℕ) (S : Finset V)
    (repS : AdjListRep (G.induce (S : Set V))) (s' : ℕ)
    (recCall : Finset V → ℕ → TimeM ℕ (Sum (List (List V)) (Finset V))) :
    List (Finset ↥(S : Set V) × Finset ↥(S : Set V)) → Finset V →
      TimeM ℕ (Sum (List (List V)) (Finset V))
  | [], best => ⟨Sum.inr best, 1⟩
  | (X_sub, J_sub) :: rest, best =>
    charge 1 <|
      seqM (timedComponents repS (fun v ↦ decide (v ∉ X_sub))) fun comps ↦
        let J : Finset V := J_sub.image Subtype.val
        seqM (mwisCompsLoop rep t' S s' recCall comps J) fun res ↦
          match res with
          | Sum.inl holes => ⟨Sum.inl holes, 0⟩
          | Sum.inr cand =>
            let best' := by
              classical
              exact if vertexSetWeight w best ≤ vertexSetWeight w cand then cand else best
            mwisFamLoop rep w t' S repS s' recCall rest best'

/-- Recursive core of the MWIS QPTAS (`main.tex:474-495`), indexed by fuel `fuel`. -/
private noncomputable def mwisRec [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (rep : AdjListRep G) (w : V → ℝ) (t' : ℕ) (γ : ℝ) (K_strata : ℕ) :
    ℕ → Finset V → ℕ → TimeM ℕ (Sum (List (List V)) (Finset V))
  | _, _, 0 => ⟨Sum.inl [], 1⟩
  | 0, _, _ + 1 => ⟨Sum.inr ∅, 1⟩
  | fuel + 1, S, s' + 1 =>
    if S = ∅ then ⟨Sum.inr ∅, 1⟩
    else
      charge 1 <|
        seqM (rep.induceFinset S) fun repS ↦
          seqM (buildBranchingFamily repS t' (heavyCoverBound S.card γ) K_strata) fun fam ↦
            mwisFamLoop rep w t' S repS s' (mwisRec rep w t' γ K_strata fuel) fam ∅

/-- Step-counted QPTAS for MWIS (`thm:mwis`, `main.tex:349-356`): given a vertex-weighted graph
`(G, w)` with `rep : AdjListRep G`, `1 ≤ s`, `1 ≤ t`, and `ε ∈ (0, 1)`, returns either an
induced minor model of `sFoldCycle s t` in `G` or a `(1 - ε)`-approximate independent set. -/
noncomputable def mwisQPTAS [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (rep : AdjListRep G) (w : V → ℝ) (s t : ℕ) (ht : 1 ≤ t) (ε : ℝ) :
    TimeM ℕ (MWISOutcome V s t) :=
  let n := Fintype.card V
  let t' := max t 4
  let β := ε / ((s + t' + natLog65 n : ℕ) : ℝ)
  let γ := β ^ 3 / (1000 * (t' : ℝ))
  let K_strata := Nat.ceil (5 / β)
  let fuel := s + natLog65 n
  charge 1 <|
    seqM (mwisRec rep w t' γ K_strata fuel Finset.univ s) fun res ↦
      match res with
      | Sum.inr I => ⟨.indepSet I, 0⟩
      | Sum.inl holes =>
        if hlen_s : holes.length = s then
          if hlen_t : ∀ r : Fin s, t ≤ (holes[r.val]'(by omega)).length then
            ⟨.minorModel (modelOfHoleList ht holes hlen_s hlen_t), 0⟩
          else ⟨.indepSet ∅, 0⟩
        else ⟨.indepSet ∅, 0⟩

/-! ### 4. Correctness, Approximation, and Time Analysis of `mwisRec` -/

/-- Exact weight of lifting a finset from `↥(S : Set V)` to `V`. -/
private lemma vertexSetWeight_image_val [DecidableEq V] {S : Finset V} {w : V → ℝ}
    (A : Finset ↥(S : Set V)) :
    vertexSetWeight w (A.image Subtype.val) = vertexSetWeight (w ∘ Subtype.val) A :=
  vertexSetWeight_image (fun _ _ _ _ h ↦ Subtype.ext h)

/-- Uniform per-node branching count `F_node` and local work `W_node` for `mwisRec`. -/
private noncomputable def mwisNodeBranch (n K_heavy K_strata : ℕ) : ℕ :=
  (n + 1) ^ K_heavy * (K_strata ^ 3 + 1) * n + 1

private noncomputable def mwisNodeLocal (n t' K_heavy K_strata : ℕ) : ℕ :=
  (n + 1) ^ 2 + 10 * (K_heavy + 1) ^ 2 * (n + 1) ^ (K_heavy + 1) +
    (n + 1) ^ K_heavy *
      ((K_strata ^ 3 + 2) * (4 * t' ^ 2 + 16 * t' + 45) * (n + 3) ^ (t' + 3) +
        (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 30) * (n + 3) ^ 4 +
        (K_strata ^ 3 + 10) * (n * (5 * n * n + 5 * n + 8) + (n + 1) ^ 2 + 10)) + 20

/-- Weight of `I' ∩ C` in `G[S]` is at most `maxIndepWeight` of `G[C.image Subtype.val]`. -/
private lemma weight_inter_comp_le_maxIndepWeight [DecidableEq V]
    {G : SimpleGraph V} {w : V → ℝ} {S : Finset V} {C I' : Finset ↥(S : Set V)}
    (hI' : (G.induce (S : Set V)).IsIndepSet (I' : Set ↥(S : Set V))) :
    vertexSetWeight (w ∘ Subtype.val) (I' ∩ C) ≤
      maxIndepWeight (G.induce ((C.image Subtype.val : Finset V) : Set V)) (w ∘ Subtype.val) := by
  let D : Finset V := C.image Subtype.val
  let f : { x // x ∈ I' ∩ C } → ↥(D : Set V) := fun x ↦
    ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, (Finset.mem_inter.mp x.2).2, rfl⟩⟩
  let IC : Finset ↥(D : Set V) := (I' ∩ C).attach.image f
  have hIC_indep : (G.induce (D : Set V)).IsIndepSet (IC : Set ↥(D : Set V)) := by
    intro a ha b hb hne hadj
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨xa, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨xb, _, rfl⟩
    dsimp only [f] at hne
    exact hI' (Finset.mem_inter.mp xa.2).1 (Finset.mem_inter.mp xb.2).1
      (fun h ↦ hne (Subtype.ext (congrArg (fun z : ↥(S : Set V) ↦ z.1) h))) hadj
  have hIC_w : vertexSetWeight (w ∘ Subtype.val) IC =
      vertexSetWeight (w ∘ Subtype.val) (I' ∩ C) := by
    dsimp only [IC]
    rw [vertexSetWeight_image (f := f) (fun a _ b _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : ↥(D : Set V) ↦ z.1) h)))]
    exact vertexSetWeight_attach (w ∘ Subtype.val) (I' ∩ C)
  exact hIC_w ▸ vertexSetWeight_le_maxIndepWeight hIC_indep

/-- Inductive correctness, `(1 - β)^μ` approximation, and explicit exponential-in-`fuel` time bound
for `mwisRec` (`main.tex:497-530`). -/
private lemma mwisRec_spec [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (rep : AdjListRep G) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {t' : ℕ} (ht' : 4 ≤ t') {β : ℝ} (hβ0 : 0 < β) (hβ5 : β ≤ 1 / 5) :
    let n := Fintype.card V
    let γ := β ^ 3 / (1000 * (t' : ℝ))
    let K_heavy := heavyCoverBound n γ
    let K_strata := Nat.ceil (5 / β)
    let B := mwisNodeBranch n K_heavy K_strata
    let W := mwisNodeLocal n t' K_heavy K_strata
    ∀ (fuel : ℕ) (S : Finset V) (s' : ℕ),
      s' + natLog65 S.card ≤ fuel →
      let res := mwisRec rep w t' γ K_strata fuel S s'
      res.time ≤ B ^ fuel * (W + 1) ∧
      match res.ret with
      | Sum.inl holes => holes.length = s' ∧ IsDisjointHoleList G t' S holes
      | Sum.inr I =>
        I ⊆ S ∧ G.IsIndepSet (I : Set V) ∧
        (1 - β) ^ (s' + natLog65 S.card) *
          maxIndepWeight (G.induce (S : Set V)) (w ∘ Subtype.val) ≤ vertexSetWeight w I := by
  classical
  intro n γ K_heavy K_strata B W
  obtain ⟨hK25, hγ0, hγ1, _, _, _, _⟩ := branchParams_arith ht' hβ0 hβ5
  have h1β_nn : 0 ≤ 1 - β := by linarith
  have h1β_le1 : 1 - β ≤ 1 := by linarith
  have hB_pos : 1 ≤ B := by simp [B, mwisNodeBranch]
  intro fuel
  induction fuel with
  | zero =>
    intro S s' hfuel
    cases s' with
    | zero =>
      refine ⟨by simp [mwisRec], rfl, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
    | succ s'' => omega
  | succ fuel ih =>
    intro S s' hfuel
    cases s' with
    | zero =>
      refine ⟨by
          simp only [mwisRec]
          exact Nat.mul_pos (Nat.one_le_pow _ _ hB_pos) (by omega),
        rfl, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
    | succ s'' =>
      dsimp only [mwisRec]
      split_ifs with hSempty
      · subst hSempty
        refine ⟨Nat.mul_pos (Nat.one_le_pow _ _ hB_pos) (by omega),
          Finset.Subset.refl _, by simp [SimpleGraph.IsIndepSet], ?_⟩
        have hzero : maxIndepWeight (G.induce ((∅ : Finset V) : Set V)) (w ∘ Subtype.val) = 0 := by
          obtain ⟨I', _, hEq⟩ := exists_maxIndepWeight
            (G.induce ((∅ : Finset V) : Set V)) (w ∘ Subtype.val)
          have hI'e : I' = ∅ := by
            ext x; exact absurd (Finset.mem_coe.mp x.2) (Finset.notMem_empty x.1)
          rw [← hEq, hI'e, vertexSetWeight_empty]
        rw [hzero, mul_zero, vertexSetWeight_empty]
      · have hSpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSempty)
        have hS_le_n : S.card ≤ n := Finset.card_le_univ S
        have hcardS : Fintype.card ↥(S : Set V) = S.card := by simp
        have hrepS_t : (rep.induceFinset S).time ≤ (n + 1) ^ 2 + 1 := rep.induceFinset_time_le S
        set repS := (rep.induceFinset S).ret
        have hX := claim_set_X repS (w := w ∘ Subtype.val) (fun v ↦ hw v.1) ht' hβ0 hβ5
        obtain ⟨hX_len, hX_t, hX_sound, hX_light⟩ := hX
        set fam := (buildBranchingFamily repS t' (heavyCoverBound S.card γ) K_strata).ret
        have hKh_le : heavyCoverBound S.card γ ≤ K_heavy := heavyCoverBound_mono hγ0 hS_le_n
        have hpow_Kh : (S.card + 1) ^ heavyCoverBound S.card γ ≤ (n + 1) ^ K_heavy :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hKh_le)
        have hfam_len : fam.length ≤ (n + 1) ^ K_heavy * (K_strata ^ 3 + 1) := by
          have h1 : fam.length ≤ (S.card + 1) ^ heavyCoverBound S.card γ * (K_strata ^ 3 + 1) := by
            simpa [fam, hcardS] using hX_len
          exact h1.trans (Nat.mul_le_mul_right _ hpow_Kh)
        -- Uniform bound on `mwisCompsLoop` for any valid `(X_sub, J_sub) ∈ fam`.
        have hfind_out_t : ∀ D : Finset V,
            let outside := S \ closedNbhdFinset G D
            (rep.induceFinset outside).time +
              (findShortestLongHole (rep.induceFinset outside).ret t').time ≤
            (n + 1) ^ 2 + 1 + (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) := by
          intro D outside
          have h1 : (rep.induceFinset outside).time ≤ (n + 1) ^ 2 + 1 :=
            rep.induceFinset_time_le outside
          have hfh := lemma_find_hole (rep.induceFinset outside).ret ht'
          have hco : Fintype.card ↥(outside : Set V) ≤ n := Fintype.card_subtype_le _
          have hEo : (G.induce (outside : Set V)).edgeFinset.card ≤ n * n :=
            (card_edgeFinset_le_sq _).trans (Nat.mul_le_mul hco hco)
          have hpow1 : (Fintype.card ↥(outside : Set V) + 1) ^ t' ≤ (n + 3) ^ t' :=
            Nat.pow_le_pow_left (by omega) t'
          have hpow2 : Fintype.card ↥(outside : Set V) +
              (G.induce (outside : Set V)).edgeFinset.card + 1 ≤ (n + 3) ^ 3 := by
            have hcube : (n + 3) ^ 3 = n * n * n + 9 * n * n + 27 * n + 27 := by ring
            have hsq : n * n ≤ 9 * n * n := by
              have : 9 * n * n = 9 * (n * n) := by ring
              omega
            omega
          have hm := Nat.mul_le_mul hpow1 hpow2
          rw [← pow_add] at hm
          have hm' := Nat.mul_le_mul_left (4 * t' ^ 2 + 16 * t' + 36) hm
          have hfh' : (findShortestLongHole (rep.induceFinset outside).ret t').time ≤
              (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) := by
            calc
              (findShortestLongHole (rep.induceFinset outside).ret t').time
                ≤ (4 * t' ^ 2 + 16 * t' + 36) * ((Fintype.card ↥(outside : Set V) + 1) ^ t' *
                    (Fintype.card ↥(outside : Set V) +
                      (G.induce (outside : Set V)).edgeFinset.card + 1)) := by
                  simpa [mul_assoc] using hfh.1
              _ ≤ _ := hm'
          exact Nat.add_le_add h1 hfh'
        -- Helper: exact spec of `mwisCompsLoop` on a pairwise-disjoint list of valid components.
        have hcomps_spec : ∀ (X_sub J_sub : Finset ↥(S : Set V)),
            (X_sub, J_sub) ∈ fam →
            ∀ (cs : List (Finset ↥(S : Set V))) (acc : Finset V),
              cs.Pairwise Disjoint →
              (∀ C ∈ cs, C.Nonempty ∧ (∀ v ∈ C, v ∉ X_sub) ∧
                ((G.induce (S : Set V)).induce (C : Set ↥(S : Set V))).Connected ∧
                (∀ u ∈ C, ∀ w : ↥(S : Set V), w ∉ X_sub → (G.induce (S : Set V)).Adj u w → w ∈ C)) →
              acc ⊆ S → G.IsIndepSet (acc : Set V) →
              (∀ C ∈ cs, ∀ u ∈ acc, ∀ v ∈ C, u ≠ v.1 ∧ ¬ G.Adj u v.1) →
              let res := mwisCompsLoop rep t' S s'' (mwisRec rep w t' γ K_strata fuel) cs acc
              res.time ≤ cs.length * (B ^ fuel * (W + 1) + 1) +
                  (n * n + (n + 1) ^ 2 + (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) + 3) ∧
              match res.ret with
              | Sum.inl holes => holes.length = s'' + 1 ∧ IsDisjointHoleList G t' S holes
              | Sum.inr I =>
                I ⊆ S ∧ G.IsIndepSet (I : Set V) ∧
                ∀ (I' : Finset ↥(S : Set V)),
                  (G.induce (S : Set V)).IsIndepSet (I' : Set ↥(S : Set V)) →
                  vertexSetWeight w acc +
                    (1 - β) ^ (s'' + natLog65 S.card) *
                      ∑ C ∈ cs.toFinset, vertexSetWeight (w ∘ Subtype.val) (I' ∩ C) ≤
                    vertexSetWeight w I := by
          intro X_sub J_sub hp_fam cs
          have hp_sound := hX_sound (X_sub, J_sub) (by simpa [fam, hcardS] using hp_fam)
          induction cs with
          | nil =>
            intro acc _ _ haccS haccI _
            refine ⟨by simp [mwisCompsLoop], haccS, haccI, fun I' _ ↦ by simp⟩
          | cons C rest ihc =>
            intro acc hpw hcs haccS haccI hacc_sep
            have hC_prop := hcs C List.mem_cons_self
            obtain ⟨hCne, hCsub, hCconn, hCcl⟩ := hC_prop
            simp only [mwisCompsLoop, charge_ret, charge_time]
            set D : Finset V := C.image Subtype.val
            have hD_card : D.card = C.card :=
              Finset.card_image_of_injective C Subtype.val_injective
            have hD_subS : D ⊆ S := fun v hv ↦ by
              rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
            have hpw_cons := List.pairwise_cons.mp hpw
            have hC_not_rest : C ∉ rest := fun hmem ↦ by
              obtain ⟨x, hx⟩ := hCne
              exact Finset.disjoint_left.mp (hpw_cons.1 C hmem) hx hx
            have hinr_step : ∀ (I_D : Finset V) (k : ℕ),
                k ≤ s'' + natLog65 S.card →
                I_D ⊆ D → G.IsIndepSet (I_D : Set V) →
                (1 - β) ^ k * maxIndepWeight (G.induce (D : Set V)) (w ∘ Subtype.val) ≤
                  vertexSetWeight w I_D →
                (mwisCompsLoop rep t' S s'' (mwisRec rep w t' γ K_strata fuel)
                    rest (acc ∪ I_D)).time ≤
                  rest.length * (B ^ fuel * (W + 1) + 1) +
                  (n * n + (n + 1) ^ 2 +
                    (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) + 3) ∧
                match (mwisCompsLoop rep t' S s'' (mwisRec rep w t' γ K_strata fuel)
                    rest (acc ∪ I_D)).ret with
                | Sum.inl holes => holes.length = s'' + 1 ∧ IsDisjointHoleList G t' S holes
                | Sum.inr I =>
                  I ⊆ S ∧ G.IsIndepSet (I : Set V) ∧
                  ∀ (I' : Finset ↥(S : Set V)),
                    (G.induce (S : Set V)).IsIndepSet (I' : Set ↥(S : Set V)) →
                    vertexSetWeight w acc +
                      (1 - β) ^ (s'' + natLog65 S.card) *
                        ∑ C' ∈ (C :: rest).toFinset,
                          vertexSetWeight (w ∘ Subtype.val) (I' ∩ C') ≤
                      vertexSetWeight w I := by
              intro I_D k hk hID_sub hID_indep hID_w
              have hdisj_acc_ID : Disjoint acc I_D := by
                rw [Finset.disjoint_left]
                intro u huA huID
                rcases Finset.mem_image.mp (hID_sub huID) with ⟨x, hxC, rfl⟩
                exact (hacc_sep C List.mem_cons_self x.1 huA x hxC).1 rfl
              have hunion_indep : G.IsIndepSet ((acc ∪ I_D : Finset V) : Set V) := by
                intro u hu v hv hne hadj
                simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hu hv
                rcases hu with huA | huD <;> rcases hv with hvA | hvD
                · exact haccI huA hvA hne hadj
                · rcases Finset.mem_image.mp (hID_sub hvD) with ⟨x, hxC, rfl⟩
                  exact (hacc_sep C List.mem_cons_self u huA x hxC).2 hadj
                · rcases Finset.mem_image.mp (hID_sub huD) with ⟨x, hxC, rfl⟩
                  exact (hacc_sep C List.mem_cons_self v hvA x hxC).2 hadj.symm
                · exact hID_indep huD hvD hne hadj
              have hunion_sep : ∀ C' ∈ rest, ∀ u ∈ acc ∪ I_D, ∀ v ∈ C',
                  u ≠ v.1 ∧ ¬ G.Adj u v.1 := by
                intro C' hC' u hu v hv
                rcases Finset.mem_union.mp hu with huA | huD
                · exact hacc_sep C' (List.mem_cons_of_mem C hC') u huA v hv
                · rcases Finset.mem_image.mp (hID_sub huD) with ⟨x, hxC, rfl⟩
                  have hdisjCC' : Disjoint C C' := hpw_cons.1 C' hC'
                  refine ⟨fun heq ↦ Finset.disjoint_left.mp hdisjCC' hxC (Subtype.ext heq ▸ hv),
                    fun hadj ↦ ?_⟩
                  have hv_nX := (hcs C' (List.mem_cons_of_mem C hC')).2.1 v hv
                  exact Finset.disjoint_left.mp hdisjCC' (hCcl x hxC v hv_nX hadj) hv
              obtain ⟨nt, nspec⟩ := ihc (acc ∪ I_D) hpw_cons.2
                (fun C' hC' ↦ hcs C' (List.mem_cons_of_mem C hC'))
                (Finset.union_subset haccS (hID_sub.trans hD_subS)) hunion_indep hunion_sep
              refine ⟨nt, ?_⟩
              cases hres2 : (mwisCompsLoop rep t' S s'' (mwisRec rep w t' γ K_strata fuel)
                    rest (acc ∪ I_D)).ret with
              | inl holes => rw [hres2] at nspec; exact nspec
              | inr I =>
                rw [hres2] at nspec
                obtain ⟨hIS, hII, hIw⟩ := nspec
                refine ⟨hIS, hII, fun I' hI' ↦ ?_⟩
                have h1 := hIw I' hI'
                have htoF : (C :: rest).toFinset = insert C rest.toFinset := List.toFinset_cons
                rw [htoF, Finset.sum_insert (by simp [hC_not_rest])]
                have hacc_add : vertexSetWeight w (acc ∪ I_D) =
                    vertexSetWeight w acc + vertexSetWeight w I_D :=
                  vertexSetWeight_union_of_disjoint hdisj_acc_ID
                have hIC_le : vertexSetWeight (w ∘ Subtype.val) (I' ∩ C) ≤
                    maxIndepWeight (G.induce (D : Set V)) (w ∘ Subtype.val) :=
                  weight_inter_comp_le_maxIndepWeight hI'
                have hpow_ge : (1 - β) ^ (s'' + natLog65 S.card) ≤ (1 - β) ^ k :=
                  pow_le_pow_of_le_one h1β_nn h1β_le1 hk
                have hIC_nn : 0 ≤ vertexSetWeight (w ∘ Subtype.val) (I' ∩ C) :=
                  Finset.sum_nonneg fun x _ ↦ hw x.1
                have hID_ge : (1 - β) ^ (s'' + natLog65 S.card) *
                    vertexSetWeight (w ∘ Subtype.val) (I' ∩ C) ≤ vertexSetWeight w I_D := by
                  calc _ ≤ (1 - β) ^ k * vertexSetWeight (w ∘ Subtype.val) (I' ∩ C) :=
                        mul_le_mul_of_nonneg_right hpow_ge hIC_nn
                    _ ≤ (1 - β) ^ k * maxIndepWeight (G.induce (D : Set V)) (w ∘ Subtype.val) :=
                        mul_le_mul_of_nonneg_left hIC_le (pow_nonneg h1β_nn _)
                    _ ≤ vertexSetWeight w I_D := hID_w
                rw [hacc_add] at h1
                linarith
            split_ifs with hsmall
            · -- Small component: `6 * C.card ≤ 5 * S.card` ⇒ `natLog65` drops by 1.
              have hdrop : natLog65 D.card + 1 ≤ natLog65 S.card :=
                natLog65_five_sixths hSpos (by omega)
              obtain ⟨rt, rspec⟩ := ih D (s'' + 1) (by omega)
              simp only [seqM_ret, seqM_time]
              cases hres : (mwisRec rep w t' γ K_strata fuel D (s'' + 1)).ret with
              | inl holes =>
                rw [hres] at rspec
                refine ⟨?_, rspec.1, rspec.2.mono hD_subS⟩
                have hmul : (rest.length + 1) * (B ^ fuel * (W + 1) + 1) =
                    rest.length * (B ^ fuel * (W + 1) + 1) + (B ^ fuel * (W + 1) + 1) :=
                  Nat.succ_mul _ _
                simp only [List.length_cons]; omega
              | inr I_D =>
                rw [hres] at rspec
                obtain ⟨hID_sub, hID_indep, hID_w⟩ := rspec
                obtain ⟨nt, nspec⟩ := hinr_step I_D (s'' + 1 + natLog65 D.card) (by omega)
                  hID_sub hID_indep hID_w
                refine ⟨?_, nspec⟩
                have hmul : (rest.length + 1) * (B ^ fuel * (W + 1) + 1) =
                    rest.length * (B ^ fuel * (W + 1) + 1) + (B ^ fuel * (W + 1) + 1) :=
                  Nat.succ_mul _ _
                simp only [List.length_cons]; omega
            · -- Large component: `5 * S.card < 6 * C.card` ⇒ Property 2a holds, drop `s''`.
              have hC_sub_card : D.card ≤ S.card := Finset.card_le_card hD_subS
              have hlog_le : natLog65 D.card ≤ natLog65 S.card := natLog65_mono hC_sub_card
              obtain ⟨rt, rspec⟩ := ih D s'' (by omega)
              simp only [seqM_ret, seqM_time]
              cases hres : (mwisRec rep w t' γ K_strata fuel D s'').ret with
              | inl holes =>
                rw [hres] at rspec
                set outside : Finset V := S \ closedNbhdFinset G D
                have hfh_out := lemma_find_hole (rep.induceFinset outside).ret ht'
                have hout_t : (rep.induceFinset outside).time +
                    (findShortestLongHole (rep.induceFinset outside).ret t').time ≤
                    (n + 1) ^ 2 + 1 + (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) :=
                  hfind_out_t D
                -- Property 2a guarantees `G.induce outside` has a long hole!
                have h2a := hp_sound.2.2 C hCne hCsub hCconn hCcl
                have hex_hole : HasLongHole (G.induce (outside : Set V)) t' := by
                  rcases h2a with ⟨H_sub, hH_hole, hH_sep⟩ | hbad
                  · rw [hasLongHole_iff]
                    have hsub_out : ∀ v ∈ H_sub, v.1 ∈ outside := fun v hv ↦ by
                      refine Finset.mem_sdiff.mpr ⟨v.2, fun hnb ↦ ?_⟩
                      rcases mem_closedNbhdFinset_iff.mp hnb with hvD | ⟨u, huD, huv⟩
                      · rcases Finset.mem_image.mp hvD with ⟨x, hxC, hxv⟩
                        exact (hH_sep v hv x hxC).1 (Subtype.ext hxv)
                      · rcases Finset.mem_image.mp huD with ⟨x, hxC, rfl⟩
                        exact (hH_sep v hv x hxC).2 huv.symm
                    let H_out : List ↥(outside : Set V) :=
                      H_sub.attach.map fun ⟨v, hv⟩ ↦ ⟨v.1, hsub_out v hv⟩
                    have hmap_eq : H_out.map Subtype.val = H_sub.map Subtype.val :=
                      List.ext_getElem (by simp [H_out]) fun i h1 h2 ↦ by simp [H_out]
                    exact ⟨H_out, isHoleList_map_val_iff.mp
                      (hmap_eq ▸ isHoleList_map_val_iff.mpr hH_hole)⟩
                  · rw [hcardS] at hbad; exact (hsmall hbad).elim
                simp only [charge_ret, charge_time, seqM_ret, seqM_time]
                cases hopt_out : (findShortestLongHole (rep.induceFinset outside).ret t').ret with
                | none =>
                  have hno : ¬ HasLongHole (G.induce (outside : Set V)) t' := by
                    simpa [hopt_out] using hfh_out.2
                  exact (hno hex_hole).elim
                | some H₀ =>
                  have hH₀_hole : IsHoleList (G.induce (outside : Set V)) t' H₀ :=
                    (isShortestLongHole_iff.mp (by simpa [hopt_out] using hfh_out.2)).1
                  refine ⟨?_, ?_, ?_⟩
                  · have hmul : (rest.length + 1) * (B ^ fuel * (W + 1) + 1) =
                        rest.length * (B ^ fuel * (W + 1) + 1) + (B ^ fuel * (W + 1) + 1) :=
                      Nat.succ_mul _ _
                    have hts : (Fintype.card V) * (Fintype.card V) = n * n := rfl
                    simp only [List.length_cons]
                    omega
                  · simp [rspec.1]
                  · refine ⟨fun H hH ↦ ?_,
                        List.pairwise_cons.mpr ⟨fun H₂ hH₂ u hu v hv ↦ ?_, rspec.2.2⟩⟩
                    · rcases List.mem_cons.mp hH with rfl | hH'
                      · refine ⟨isHoleList_map_val_iff.mpr hH₀_hole, fun v hv ↦ ?_⟩
                        rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
                        exact (Finset.mem_sdiff.mp x.2).1
                      · exact ⟨(rspec.2.1 H hH').1, fun v hv ↦ hD_subS ((rspec.2.1 H hH').2 v hv)⟩
                    · rcases List.mem_map.mp hu with ⟨x, _, rfl⟩
                      have hvD : v ∈ D := (rspec.2.1 H₂ hH₂).2 v hv
                      have hx_notD := (Finset.mem_sdiff.mp x.2).2
                      refine ⟨fun heq ↦
                          hx_notD (mem_closedNbhdFinset_iff.mpr (Or.inl (heq ▸ hvD))),
                        fun hadj ↦
                          hx_notD (mem_closedNbhdFinset_iff.mpr (Or.inr ⟨v, hvD, hadj.symm⟩))⟩
              | inr I_D =>
                rw [hres] at rspec
                obtain ⟨hID_sub, hID_indep, hID_w⟩ := rspec
                obtain ⟨nt, nspec⟩ := hinr_step I_D (s'' + natLog65 D.card) (by omega)
                  hID_sub hID_indep hID_w
                refine ⟨?_, nspec⟩
                have hmul : (rest.length + 1) * (B ^ fuel * (W + 1) + 1) =
                    rest.length * (B ^ fuel * (W + 1) + 1) + (B ^ fuel * (W + 1) + 1) :=
                  Nat.succ_mul _ _
                simp only [List.length_cons]; omega
        -- Now prove `mwisFamLoop` spec by induction on `pairs ⊆ fam`!
        have hfam_loop_spec : ∀ (ps : List (Finset ↥(S : Set V) × Finset ↥(S : Set V)))
            (best : Finset V),
            (∀ p ∈ ps, p ∈ fam) → best ⊆ S → G.IsIndepSet (best : Set V) →
            let res := mwisFamLoop rep w t' S repS s'' (mwisRec rep w t' γ K_strata fuel) ps best
            res.time ≤ ps.length * (n * (B ^ fuel * (W + 1) + 1) +
                (n * (4 * n + 2 * n * n + 5) + 1) +
                (n * n + (n + 1) ^ 2 + (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) + 4)) + 1 ∧
            match res.ret with
            | Sum.inl holes => holes.length = s'' + 1 ∧ IsDisjointHoleList G t' S holes
            | Sum.inr I =>
              I ⊆ S ∧ G.IsIndepSet (I : Set V) ∧
              vertexSetWeight w best ≤ vertexSetWeight w I ∧
              ∀ p ∈ ps, ∀ (I' : Finset ↥(S : Set V)),
                (G.induce (S : Set V)).IsIndepSet (I' : Set ↥(S : Set V)) →
                p.2 ⊆ I' →
                (1 - β) ^ (s'' + natLog65 S.card) *
                  (vertexSetWeight (w ∘ Subtype.val) I' -
                    vertexSetWeight (w ∘ Subtype.val) ((p.1 \ p.2) ∩ I')) ≤
                vertexSetWeight w I := by
          intro ps
          induction ps with
          | nil =>
            intro best _ hbS hbI
            refine ⟨by simp [mwisFamLoop], hbS, hbI, le_rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
          | cons p rest ihp =>
            intro best hps hbS hbI
            rcases p with ⟨X_sub, J_sub⟩
            have hp_fam : (X_sub, J_sub) ∈ fam := hps _ List.mem_cons_self
            have hp_sound := hX_sound (X_sub, J_sub) (by simpa [fam, hcardS] using hp_fam)
            have htc := timedComponents_spec repS (fun v ↦ decide (v ∉ X_sub))
            obtain ⟨htc_t, htc_len, htc_pw, htc_prop, htc_cov⟩ := htc
            simp only [mwisFamLoop, charge_ret, charge_time, seqM_ret, seqM_time]
            set comps := (timedComponents repS (fun v ↦ decide (v ∉ X_sub))).ret
            set J : Finset V := J_sub.image Subtype.val
            have hJS : J ⊆ S := fun v hv ↦ by
              rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
            have hJI : G.IsIndepSet (J : Set V) := by
              intro u hu v hv hne hadj
              rcases Finset.mem_image.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
              rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨y, hy, rfl⟩
              exact hp_sound.1 hx hy (fun h ↦ hne (congrArg Subtype.val h)) hadj
            have hJsep : ∀ C ∈ comps, ∀ u ∈ J, ∀ v ∈ C, u ≠ v.1 ∧ ¬ G.Adj u v.1 := by
              intro C hC u hu v hv
              rcases Finset.mem_image.mp hu with ⟨x, hxJ, rfl⟩
              have hv_nX : v ∉ X_sub := by
                have := (htc_prop C hC).2.1 v hv; simpa using this
              refine ⟨fun heq ↦ hv_nX (hp_sound.2.1 (mem_closedNbhdFinset_iff.mpr
                  (Or.inl (Subtype.ext heq.symm ▸ hxJ)))),
                fun hadj ↦ hv_nX (hp_sound.2.1 (mem_closedNbhdFinset_iff.mpr
                  (Or.inr ⟨x, hxJ, hadj⟩)))⟩
            have hcl := hcomps_spec X_sub J_sub hp_fam comps J htc_pw
              (fun C hC ↦ by
                obtain ⟨h1, h2, h3, h4⟩ := htc_prop C hC
                exact ⟨h1, fun v hv ↦ by simpa using h2 v hv, h3,
                  fun u hu w hw hadj ↦ h4 u hu w (by simpa using hw) hadj⟩)
              hJS hJI hJsep
            obtain ⟨hcl_t, hcl_spec⟩ := hcl
            have hE_S : (G.induce (S : Set V)).edgeFinset.card ≤ n * n :=
              (card_edgeFinset_le_sq _).trans (Nat.mul_le_mul (by omega) (by omega))
            have htc_t' : (timedComponents repS (fun v ↦ decide (v ∉ X_sub))).time ≤
                n * (4 * n + 2 * n * n + 5) + 1 := by
              have h2e : 2 * (G.induce (S : Set V)).edgeFinset.card ≤ 2 * n * n := by
                rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hE_S
              have h1 : 4 * Fintype.card ↥(S : Set V) +
                  2 * (G.induce (S : Set V)).edgeFinset.card + 5 ≤ 4 * n + 2 * n * n + 5 := by omega
              have h2 := Nat.mul_le_mul (show Fintype.card ↥(S : Set V) ≤ n by omega) h1
              omega
            have hcomps_le : comps.length ≤ n := by omega
            have hcl_t' : (mwisCompsLoop rep t' S s'' (mwisRec rep w t' γ K_strata fuel)
                  comps J).time ≤
                n * (B ^ fuel * (W + 1) + 1) +
                (n * n + (n + 1) ^ 2 + (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) + 3) := by
              have := Nat.mul_le_mul_right (B ^ fuel * (W + 1) + 1) hcomps_le
              omega
            cases hres : (mwisCompsLoop rep t' S s'' (mwisRec rep w t' γ K_strata fuel)
                comps J).ret with
            | inl holes =>
              rw [hres] at hcl_spec
              refine ⟨?_, hcl_spec⟩
              simp only [List.length_cons]
              set stepB := n * (B ^ fuel * (W + 1) + 1) + (n * (4 * n + 2 * n * n + 5) + 1) +
                (n * n + (n + 1) ^ 2 + (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) + 4)
              have hmul : (rest.length + 1) * stepB = rest.length * stepB + stepB :=
                Nat.succ_mul _ _
              omega
            | inr cand =>
              rw [hres] at hcl_spec
              obtain ⟨hcandS, hcandI, hcandW⟩ := hcl_spec
              set best' :=
                if vertexSetWeight w best ≤ vertexSetWeight w cand then cand else best
              have hbest'_S : best' ⊆ S := by dsimp only [best']; split_ifs <;> assumption
              have hbest'_I : G.IsIndepSet (best' : Set V) := by
                dsimp only [best']; split_ifs <;> assumption
              have hbest'_ge_best : vertexSetWeight w best ≤ vertexSetWeight w best' := by
                dsimp only [best']; split_ifs with h <;> linarith
              have hbest'_ge_cand : vertexSetWeight w cand ≤ vertexSetWeight w best' := by
                dsimp only [best']; split_ifs with h <;> linarith
              have hnext := ihp best'
                (fun q hq ↦ hps q (List.mem_cons_of_mem _ hq)) hbest'_S hbest'_I
              obtain ⟨nt, nspec⟩ := hnext
              refine ⟨?_, ?_⟩
              · simp only [List.length_cons]
                set stepB := n * (B ^ fuel * (W + 1) + 1) + (n * (4 * n + 2 * n * n + 5) + 1) +
                  (n * n + (n + 1) ^ 2 + (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) + 4)
                have hmul : (rest.length + 1) * stepB = rest.length * stepB + stepB :=
                  Nat.succ_mul _ _
                have hbest_eq :
                    (if vertexSetWeight w best ≤ vertexSetWeight w cand then cand else best) =
                      best' := rfl
                rw [hbest_eq]
                omega
              · cases hres2 : (mwisFamLoop rep w t' S repS s'' (mwisRec rep w t' γ K_strata fuel)
                    rest best').ret with
                | inl holes => rw [hres2] at nspec; exact nspec
                | inr I =>
                  rw [hres2] at nspec
                  obtain ⟨hIS, hII, hI_ge_best', hI_rest⟩ := nspec
                  refine ⟨hIS, hII, hbest'_ge_best.trans hI_ge_best', fun q hq I' hI' hq2 ↦ ?_⟩
                  rcases List.mem_cons.mp hq with rfl | hq_rest
                  · -- Show `w(J_sub) + ∑_{C ∈ comps} w(I' ∩ C) = w(I') - w((X_sub \ J_sub) ∩ I')`!
                    have hsum_comps :
                        vertexSetWeight (w ∘ Subtype.val) J_sub +
                          ∑ C ∈ comps.toFinset, vertexSetWeight (w ∘ Subtype.val) (I' ∩ C) =
                        vertexSetWeight (w ∘ Subtype.val) I' -
                          vertexSetWeight (w ∘ Subtype.val) ((X_sub \ J_sub) ∩ I') := by
                      have hdisj_f : (comps.toFinset : Set (Finset ↥(S : Set V))).PairwiseDisjoint
                          fun C ↦ I' ∩ C := by
                        intro C₁ hC₁ C₂ hC₂ hne
                        have h1 := List.mem_toFinset.mp hC₁
                        have h2 := List.mem_toFinset.mp hC₂
                        have hdisjC : Disjoint C₁ C₂ := by
                          have hpw := List.pairwise_iff_getElem.mp htc_pw
                          obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h1
                          obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h2
                          have hne_i : i₁ ≠ i₂ := fun h ↦ by subst h; exact hne rfl
                          rcases lt_or_gt_of_ne hne_i with hlt | hgt
                          · exact hpw i₁ i₂ hi₁ hi₂ hlt
                          · exact (hpw i₂ i₁ hi₂ hi₁ hgt).symm
                        exact hdisjC.mono Finset.inter_subset_right Finset.inter_subset_right
                      have hbi : ∑ C ∈ comps.toFinset,
                            vertexSetWeight (w ∘ Subtype.val) (I' ∩ C) =
                          vertexSetWeight (w ∘ Subtype.val)
                            (comps.toFinset.biUnion fun C ↦ I' ∩ C) :=
                        (vertexSetWeight_biUnion_of_pairwiseDisjoint hdisj_f).symm
                      have hbi_eq : (comps.toFinset.biUnion fun C ↦ I' ∩ C) = I' \ X_sub := by
                        ext v
                        simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_inter,
                          Finset.mem_sdiff]
                        constructor
                        · rintro ⟨C, hC, hvI', hvC⟩
                          exact ⟨hvI', by have := (htc_prop C hC).2.1 v hvC; simpa using this⟩
                        · rintro ⟨hvI', hv_nX⟩
                          obtain ⟨C, hC, hvC⟩ := htc_cov v (by simpa using hv_nX)
                          exact ⟨C, hC, hvI', hvC⟩
                      rw [hbi, hbi_eq]
                      have hpart : I' = J_sub ∪ ((X_sub \ J_sub) ∩ I') ∪ (I' \ X_sub) := by
                        ext v
                        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
                        constructor
                        · intro hv
                          by_cases hvX : v ∈ X_sub
                          · by_cases hvJ : v ∈ J_sub
                            · exact Or.inl (Or.inl hvJ)
                            · exact Or.inl (Or.inr ⟨⟨hvX, hvJ⟩, hv⟩)
                          · exact Or.inr ⟨hv, hvX⟩
                        · rintro ((hvJ | ⟨_, hv⟩) | ⟨hv, _⟩)
                          · exact hq2 hvJ
                          · exact hv
                          · exact hv
                      have hd1 : Disjoint J_sub ((X_sub \ J_sub) ∩ I') := by
                        rw [Finset.disjoint_left]
                        intro v hvJ hv
                        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).2 hvJ
                      have hd2 : Disjoint (J_sub ∪ ((X_sub \ J_sub) ∩ I')) (I' \ X_sub) := by
                        rw [Finset.disjoint_left]; intro v hv1 hv2
                        have hv_nX := (Finset.mem_sdiff.mp hv2).2
                        rcases Finset.mem_union.mp hv1 with hvJ | hvX
                        · exact hv_nX (hp_sound.2.1 (subset_closedNbhdFinset _ hvJ))
                        · exact hv_nX (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvX).1).1
                      have htot : vertexSetWeight (w ∘ Subtype.val) I' =
                          vertexSetWeight (w ∘ Subtype.val) J_sub +
                          vertexSetWeight (w ∘ Subtype.val) ((X_sub \ J_sub) ∩ I') +
                          vertexSetWeight (w ∘ Subtype.val) (I' \ X_sub) := by
                        conv_lhs => rw [hpart]
                        rw [vertexSetWeight_union_of_disjoint hd2,
                          vertexSetWeight_union_of_disjoint hd1]
                      linarith
                    have hJw : vertexSetWeight w J = vertexSetWeight (w ∘ Subtype.val) J_sub :=
                      vertexSetWeight_image_val J_sub
                    have hJnn : 0 ≤ vertexSetWeight (w ∘ Subtype.val) J_sub :=
                      Finset.sum_nonneg fun x _ ↦ hw x.1
                    have hpow_le1 : (1 - β) ^ (s'' + natLog65 S.card) ≤ 1 :=
                      pow_le_one₀ h1β_nn h1β_le1
                    have hc := hcandW I' hI'
                    rw [hJw] at hc
                    have hmulJ : (1 - β) ^ (s'' + natLog65 S.card) *
                        vertexSetWeight (w ∘ Subtype.val) J_sub ≤
                        vertexSetWeight (w ∘ Subtype.val) J_sub :=
                      mul_le_of_le_one_left hJnn hpow_le1
                    have hcomb : (1 - β) ^ (s'' + natLog65 S.card) *
                        (vertexSetWeight (w ∘ Subtype.val) I' -
                          vertexSetWeight (w ∘ Subtype.val) ((X_sub \ J_sub) ∩ I')) ≤
                        vertexSetWeight w cand := by
                      rw [← hsum_comps, mul_add]
                      exact (add_le_add hmulJ le_rfl).trans hc
                    exact hcomb.trans (hbest'_ge_cand.trans hI_ge_best')
                  · exact hI_rest q hq_rest I' hI' hq2
        -- Combine `repS`, `buildBranchingFamily`, and `mwisFamLoop`!
        have hfl := hfam_loop_spec fam ∅ (fun _ h ↦ h) (Finset.empty_subset S)
          (by simp [SimpleGraph.IsIndepSet])
        obtain ⟨hfl_t, hfl_spec⟩ := hfl
        simp only [charge_ret, charge_time, seqM_ret, seqM_time]
        refine ⟨?_, ?_⟩
        · -- Time bound: `W + (F_max * n) * (B ^ fuel * (W + 1)) ≤ B ^ (fuel + 1) * (W + 1)`!
          set stepB := n * (B ^ fuel * (W + 1) + 1) + (n * (4 * n + 2 * n * n + 5) + 1) +
            (n * n + (n + 1) ^ 2 + (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) + 4)
          have hfl_t' : (mwisFamLoop rep w t' S repS s''
                (mwisRec rep w t' γ K_strata fuel) fam ∅).time ≤
              (n + 1) ^ K_heavy * (K_strata ^ 3 + 1) * stepB + 1 :=
            hfl_t.trans (by have := Nat.mul_le_mul_right stepB hfam_len; omega)
          have hX_t' : (buildBranchingFamily repS t' (heavyCoverBound S.card γ) K_strata).time ≤
              10 * (K_heavy + 1) ^ 2 * (n + 1) ^ (K_heavy + 1) +
              (n + 1) ^ K_heavy *
                ((4 * t' ^ 2 + 16 * t' + 40) * (n + 3) ^ (t' + 3) +
                  (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 21) * (n + 3) ^ 4 +
                  (K_strata ^ 3 + 2)) + 2 := by
            have hKh1 : (S.card + 1) ^ (heavyCoverBound S.card γ + 1) ≤ (n + 1) ^ (K_heavy + 1) :=
              (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
            have hK2 : (heavyCoverBound S.card γ + 1) ^ 2 ≤ (K_heavy + 1) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
            have hterm1 : 10 * (heavyCoverBound S.card γ + 1) ^ 2 *
                  (S.card + 1) ^ (heavyCoverBound S.card γ + 1) ≤
                10 * (K_heavy + 1) ^ 2 * (n + 1) ^ (K_heavy + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 10 hK2) hKh1
            have hpow3 : (S.card + 3) ^ (t' + 3) ≤ (n + 3) ^ (t' + 3) :=
              Nat.pow_le_pow_left (by omega) _
            have hpow4 : (S.card + 3) ^ 4 ≤ (n + 3) ^ 4 := Nat.pow_le_pow_left (by omega) _
            have hterm2 : (S.card + 1) ^ heavyCoverBound S.card γ *
                  ((4 * t' ^ 2 + 16 * t' + 40) * (S.card + 3) ^ (t' + 3) +
                    (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 21) * (S.card + 3) ^ 4 +
                    (K_strata ^ 3 + 2)) ≤
                (n + 1) ^ K_heavy *
                  ((4 * t' ^ 2 + 16 * t' + 40) * (n + 3) ^ (t' + 3) +
                    (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 21) * (n + 3) ^ 4 +
                    (K_strata ^ 3 + 2)) :=
              Nat.mul_le_mul hpow_Kh (by
                have := Nat.mul_le_mul_left (4 * t' ^ 2 + 16 * t' + 40) hpow3
                have := Nat.mul_le_mul_left
                  (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 21) hpow4
                omega)
            rw [hcardS] at hX_t
            have hX_t_norm : (buildBranchingFamily repS t'
                  (heavyCoverBound S.card γ) K_strata).time ≤
                10 * (heavyCoverBound S.card γ + 1) ^ 2 *
                  (S.card + 1) ^ (heavyCoverBound S.card γ + 1) +
                (S.card + 1) ^ heavyCoverBound S.card γ *
                  ((4 * t' ^ 2 + 16 * t' + 40) * (S.card + 3) ^ (t' + 3) +
                    (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 21) * (S.card + 3) ^ 4 +
                    (K_strata ^ 3 + 2)) + 2 := hX_t
            omega
          -- Split `stepB` into recursive part `n * B ^ fuel * (W + 1)` and local part!
          have hstep_split :
              (n + 1) ^ K_heavy * (K_strata ^ 3 + 1) * stepB =
              ((n + 1) ^ K_heavy * (K_strata ^ 3 + 1) * n) * (B ^ fuel * (W + 1)) +
              (n + 1) ^ K_heavy * (K_strata ^ 3 + 1) *
                (n + (n * (4 * n + 2 * n * n + 5) + 1) +
                  (n * n + (n + 1) ^ 2 +
                    (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) + 4)) := by
            dsimp only [stepB]; ring
          have hlocal_bound :
              1 + (rep.induceFinset S).time +
                (buildBranchingFamily repS t' (heavyCoverBound S.card γ) K_strata).time +
                (n + 1) ^ K_heavy * (K_strata ^ 3 + 1) *
                  (n + (n * (4 * n + 2 * n * n + 5) + 1) +
                    (n * n + (n + 1) ^ 2 +
                      (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) + 4)) + 1 ≤
              W + 1 := by
            have h1 : (K_strata ^ 3 + 1) * ((4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3)) +
                  (4 * t' ^ 2 + 16 * t' + 40) * (n + 3) ^ (t' + 3) ≤
                (K_strata ^ 3 + 2) * (4 * t' ^ 2 + 16 * t' + 45) * (n + 3) ^ (t' + 3) := by
              have hl : (K_strata ^ 3 + 1) * ((4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3)) +
                  (4 * t' ^ 2 + 16 * t' + 40) * (n + 3) ^ (t' + 3) =
                ((K_strata ^ 3 + 1) * (4 * t' ^ 2 + 16 * t' + 36) + (4 * t' ^ 2 + 16 * t' + 40)) *
                  (n + 3) ^ (t' + 3) := by ring
              rw [hl]
              refine Nat.mul_le_mul_right ((n + 3) ^ (t' + 3)) ?_
              have hdiff : (K_strata ^ 3 + 2) * (4 * t' ^ 2 + 16 * t' + 45) =
                  ((K_strata ^ 3 + 1) * (4 * t' ^ 2 + 16 * t' + 36) + (4 * t' ^ 2 + 16 * t' + 40)) +
                    (9 * K_strata ^ 3 + 14) := by ring
              omega
            have h2 : (K_strata ^ 3 + 1) *
                  (n + (n * (4 * n + 2 * n * n + 5) + 1) + (n * n + (n + 1) ^ 2 + 4)) +
                  (K_strata ^ 3 + 2) ≤
                (K_strata ^ 3 + 10) * (n * (5 * n * n + 5 * n + 8) + (n + 1) ^ 2 + 10) := by
              set A := n + (n * (4 * n + 2 * n * n + 5) + 1) + (n * n + (n + 1) ^ 2 + 4)
              set Bpoly := n * (5 * n * n + 5 * n + 8) + (n + 1) ^ 2 + 10
              have hAB : A + 1 ≤ Bpoly := by
                have hdiff : Bpoly = A + 1 + (3 * n * n * n + 2 * n + 4) := by
                  dsimp only [A, Bpoly]; ring
                omega
              have hB1 : 1 ≤ 9 * Bpoly := by dsimp only [Bpoly]; omega
              have hmul : (K_strata ^ 3 + 1) * (A + 1) ≤ (K_strata ^ 3 + 1) * Bpoly :=
                Nat.mul_le_mul_left _ hAB
              have hsplit1 : (K_strata ^ 3 + 1) * A + (K_strata ^ 3 + 2) =
                  (K_strata ^ 3 + 1) * (A + 1) + 1 := by ring
              have hsplit2 : (K_strata ^ 3 + 10) * Bpoly =
                  (K_strata ^ 3 + 1) * Bpoly + 9 * Bpoly := by ring
              omega
            have h3 : (n + 1) ^ K_heavy * (K_strata ^ 3 + 1) *
                  (n + (n * (4 * n + 2 * n * n + 5) + 1) +
                    (n * n + (n + 1) ^ 2 + (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) + 4)) +
                (n + 1) ^ K_heavy *
                  ((4 * t' ^ 2 + 16 * t' + 40) * (n + 3) ^ (t' + 3) +
                    (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 21) * (n + 3) ^ 4 +
                    (K_strata ^ 3 + 2)) ≤
                (n + 1) ^ K_heavy *
                  ((K_strata ^ 3 + 2) * (4 * t' ^ 2 + 16 * t' + 45) * (n + 3) ^ (t' + 3) +
                    (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 30) * (n + 3) ^ 4 +
                    (K_strata ^ 3 + 10) * (n * (5 * n * n + 5 * n + 8) + (n + 1) ^ 2 + 10)) := by
              have hmul :
                  (n + 1) ^ K_heavy * (K_strata ^ 3 + 1) *
                    (n + (n * (4 * n + 2 * n * n + 5) + 1) +
                      (n * n + (n + 1) ^ 2 +
                        (4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3) + 4)) =
                  (n + 1) ^ K_heavy *
                    ((K_strata ^ 3 + 1) * ((4 * t' ^ 2 + 16 * t' + 36) * (n + 3) ^ (t' + 3)) +
                      (K_strata ^ 3 + 1) *
                        (n + (n * (4 * n + 2 * n * n + 5) + 1) + (n * n + (n + 1) ^ 2 + 4))) := by
                ring
              have h4 : (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 21) * (n + 3) ^ 4 ≤
                  (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 30) * (n + 3) ^ 4 :=
                Nat.mul_le_mul_right _ (by omega)
              rw [hmul, ← mul_add]
              exact Nat.mul_le_mul_left _ (by omega)
            dsimp only [W, mwisNodeLocal]
            omega
          have hpow_ge1 : 1 ≤ B ^ fuel := Nat.one_le_pow fuel B hB_pos
          have hrec_comb : (W + 1) +
              ((n + 1) ^ K_heavy * (K_strata ^ 3 + 1) * n) * (B ^ fuel * (W + 1)) ≤
              B ^ (fuel + 1) * (W + 1) := by
            have h1 : W + 1 ≤ 1 * (B ^ fuel * (W + 1)) := by
              rw [one_mul]; exact Nat.le_mul_of_pos_left _ hpow_ge1
            have h2 : B = (n + 1) ^ K_heavy * (K_strata ^ 3 + 1) * n + 1 := rfl
            calc (W + 1) + ((n + 1) ^ K_heavy * (K_strata ^ 3 + 1) * n) * (B ^ fuel * (W + 1))
                ≤ 1 * (B ^ fuel * (W + 1)) +
                    ((n + 1) ^ K_heavy * (K_strata ^ 3 + 1) * n) * (B ^ fuel * (W + 1)) :=
                  Nat.add_le_add_right h1 _
              _ = B * (B ^ fuel * (W + 1)) := by rw [h2]; ring
              _ = B ^ (fuel + 1) * (W + 1) := by rw [pow_succ']; ring
          change 1 + ((rep.induceFinset S).time +
              ((buildBranchingFamily repS t' (heavyCoverBound S.card γ) K_strata).time +
                (mwisFamLoop rep w t' S repS s'' (mwisRec rep w t' γ K_strata fuel) fam ∅).time)) ≤
            B ^ (fuel + 1) * (W + 1)
          omega
        · cases hres_top : (mwisFamLoop rep w t' S repS s'' (mwisRec rep w t' γ K_strata fuel)
              fam ∅).ret with
          | inl holes => rw [hres_top] at hfl_spec; exact hfl_spec
          | inr I =>
            rw [hres_top] at hfl_spec
            obtain ⟨hIS, hII, _, hI_fam⟩ := hfl_spec
            refine ⟨hIS, hII, ?_⟩
            obtain ⟨I', hI'_indep, hI'_opt⟩ := exists_maxIndepWeight (G.induce (S : Set V))
              (w ∘ Subtype.val)
            obtain ⟨p, hp_mem, hp_sub, hp_light⟩ := hX_light I' hI'_indep
            have hp_fam' : p ∈ fam := by simpa [fam, hcardS] using hp_mem
            have hge := hI_fam p hp_fam' I' hI'_indep hp_sub
            have hdiff : (1 - β) * vertexSetWeight (w ∘ Subtype.val) I' ≤
                vertexSetWeight (w ∘ Subtype.val) I' -
                  vertexSetWeight (w ∘ Subtype.val) ((p.1 \ p.2) ∩ I') := by linarith
            calc (1 - β) ^ (s'' + 1 + natLog65 S.card) *
                  maxIndepWeight (G.induce (S : Set V)) (w ∘ Subtype.val)
                = (1 - β) ^ (s'' + natLog65 S.card) *
                    ((1 - β) * vertexSetWeight (w ∘ Subtype.val) I') := by
                  rw [← hI'_opt,
                    show s'' + 1 + natLog65 S.card = (s'' + natLog65 S.card) + 1 by omega,
                    pow_succ]; ring
              _ ≤ (1 - β) ^ (s'' + natLog65 S.card) *
                    (vertexSetWeight (w ∘ Subtype.val) I' -
                      vertexSetWeight (w ∘ Subtype.val) ((p.1 \ p.2) ∩ I')) :=
                  mul_le_mul_of_nonneg_left hdiff (pow_nonneg h1β_nn _)
              _ ≤ vertexSetWeight w I := hge

/-! ### 5. Quasipolynomial Time Bound and Theorem 1 (`thm:mwis`) -/

/-- Explicit upper bound on the step count of `mwisQPTAS` as a function of `n = |V(G)|`. -/
noncomputable def mwisTimeBound (s t : ℕ) (ε : ℝ) (n : ℕ) : ℕ :=
  let t' := max t 4
  let β := ε / ((s + t' + natLog65 n : ℕ) : ℝ)
  let γ := β ^ 3 / (1000 * (t' : ℝ))
  let K_heavy := heavyCoverBound n γ
  let K_strata := Nat.ceil (5 / β)
  let fuel := s + natLog65 n
  1 + (mwisNodeBranch n K_heavy K_strata) ^ fuel * (mwisNodeLocal n t' K_heavy K_strata + 1)

/-- Elementary domination: `k ≤ (n + 2) ^ k` for all `n, k : ℕ`. -/
private lemma le_add_two_pow (n k : ℕ) : k ≤ (n + 2) ^ k :=
  (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left (by omega) k)

/-- Per-node branching and local-work polynomial-power upper bound. -/
private lemma mwisNode_le_pow {n t' A₁ A₂ L K_heavy K_strata : ℕ}
    (hL1 : 1 ≤ L) (hKs_le : K_strata ≤ 6 * A₁ * L) (hKh_le : K_heavy ≤ A₂ * L ^ 4) :
    let M : ℕ := 20 * A₂ + 100 * A₁ + 20 * t' + 200
    mwisNodeBranch n K_heavy K_strata ≤ (n + 2) ^ (M * L ^ 4) ∧
      mwisNodeLocal n t' K_heavy K_strata + 1 ≤ (n + 2) ^ (M * L ^ 4) := by
  intro M
  have hL_pow : L ≤ L ^ 4 := by
    have : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hL1
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * L ^ 3 := Nat.mul_le_mul_left L this
      _ = L ^ 4 := by ring
  have hL4_ge1 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L hL1
  have h3_le : n + 3 ≤ (n + 2) ^ 2 := by
    have : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    omega
  have hKs_pow : K_strata + 10 ≤ (n + 2) ^ (6 * A₁ * L + 10) :=
    (by omega : K_strata + 10 ≤ 6 * A₁ * L + 10).trans (le_add_two_pow n _)
  have hKs3_pow : (K_strata + 10) ^ 3 ≤ (n + 2) ^ (18 * A₁ * L + 30) := by
    calc (K_strata + 10) ^ 3 ≤ ((n + 2) ^ (6 * A₁ * L + 10)) ^ 3 := Nat.pow_le_pow_left hKs_pow 3
      _ = (n + 2) ^ ((6 * A₁ * L + 10) * 3) := (pow_mul _ _ _).symm
      _ = (n + 2) ^ (18 * A₁ * L + 30) := by ring_nf
  have hKs3_exp : (K_strata + 10) ^ 3 =
      K_strata ^ 3 + 30 * K_strata ^ 2 + 300 * K_strata + 1000 := by ring
  have hKh_pow : (K_heavy + 1) ^ 2 ≤ (n + 2) ^ (2 * A₂ * L ^ 4 + 2) := by
    have h1 : K_heavy + 1 ≤ (n + 2) ^ (A₂ * L ^ 4 + 1) :=
      (by omega : K_heavy + 1 ≤ A₂ * L ^ 4 + 1).trans (le_add_two_pow n _)
    calc (K_heavy + 1) ^ 2 ≤ ((n + 2) ^ (A₂ * L ^ 4 + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (n + 2) ^ (2 * A₂ * L ^ 4 + 2) := by rw [← pow_mul]; ring_nf
  refine ⟨?_, ?_⟩
  · dsimp only [mwisNodeBranch]
    have h1 : (n + 1) ^ K_heavy ≤ (n + 2) ^ (A₂ * L ^ 4) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hKh_le)
    have h2 : K_strata ^ 3 + 1 ≤ (K_strata + 10) ^ 3 := by omega
    have h3 : n ≤ (n + 2) ^ 1 := by simp only [pow_one]; omega
    have hmul : (n + 1) ^ K_heavy * (K_strata ^ 3 + 1) * n ≤
        (n + 2) ^ (A₂ * L ^ 4) * (n + 2) ^ (18 * A₁ * L + 30) * (n + 2) ^ 1 :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 (h2.trans hKs3_pow)) h3
    have hsum : (n + 1) ^ K_heavy * (K_strata ^ 3 + 1) * n + 1 ≤
        (n + 2) ^ (A₂ * L ^ 4 + (18 * A₁ * L + 30) + 2) := by
      set E := A₂ * L ^ 4 + (18 * A₁ * L + 30) + 1
      have hge1 : 1 ≤ (n + 2) ^ E := Nat.one_le_pow _ _ (by omega)
      have hpow : (n + 2) ^ (A₂ * L ^ 4) * (n + 2) ^ (18 * A₁ * L + 30) * (n + 2) ^ 1 =
          (n + 2) ^ E := by rw [← pow_add, ← pow_add]
      have hsucc : (n + 2) ^ E * 2 ≤ (n + 2) ^ (E + 1) := by
        rw [pow_succ (n + 2) E]; exact Nat.mul_le_mul_left _ (Nat.le_add_left 2 n)
      have hE2 : A₂ * L ^ 4 + (18 * A₁ * L + 30) + 2 = E + 1 := by omega
      rw [hE2]; omega
    have hexp : A₂ * L ^ 4 + (18 * A₁ * L + 30) + 2 ≤ M * L ^ 4 := by
      have h18 : 18 * A₁ * L ≤ 18 * A₁ * L ^ 4 := Nat.mul_le_mul_left (18 * A₁) hL_pow
      have h32 : 32 ≤ 32 * L ^ 4 := Nat.le_mul_of_pos_right 32 (by omega)
      have hM : (A₂ + 18 * A₁ + 32) * L ^ 4 ≤ M * L ^ 4 :=
        Nat.mul_le_mul_right (L ^ 4) (by dsimp only [M]; omega)
      have hex : (A₂ + 18 * A₁ + 32) * L ^ 4 = A₂ * L ^ 4 + 18 * A₁ * L ^ 4 + 32 * L ^ 4 := by ring
      omega
    exact hsum.trans (Nat.pow_le_pow_right (by omega) hexp)
  · have hpowKh1 : (n + 1) ^ (K_heavy + 1) ≤ (n + 2) ^ (A₂ * L ^ 4 + 1) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hpowKh : (n + 1) ^ K_heavy ≤ (n + 2) ^ (A₂ * L ^ 4) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hKh_le)
    have hpow_t' : (n + 3) ^ (t' + 3) ≤ (n + 2) ^ (2 * t' + 6) := by
      calc (n + 3) ^ (t' + 3) ≤ ((n + 2) ^ 2) ^ (t' + 3) := Nat.pow_le_pow_left h3_le _
        _ = (n + 2) ^ (2 * t' + 6) := by rw [← pow_mul]; ring_nf
    have hpow_4 : (n + 3) ^ 4 ≤ (n + 2) ^ 8 := by
      calc (n + 3) ^ 4 ≤ ((n + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left h3_le 4
        _ = (n + 2) ^ 8 := by rw [← pow_mul]
    have ht'_coef : 4 * t' ^ 2 + 16 * t' + 45 ≤ (n + 2) ^ (2 * t' + 10) := by
      have h1 : 4 * t' ^ 2 + 16 * t' + 45 ≤ (2 * t' + 10) ^ 2 := by
        have : (2 * t' + 10) ^ 2 = 4 * t' ^ 2 + 40 * t' + 100 := by ring
        omega
      have h2 : 2 * t' + 10 ≤ (n + 2) ^ (t' + 5) := by
        have h2p : 2 * (t' + 5) ≤ (n + 2) ^ (t' + 5) := by
          calc 2 * (t' + 5) ≤ 2 * 2 ^ (t' + 4) := by
                have := Nat.lt_two_pow_self (n := t' + 4)
                omega
            _ = 2 ^ (t' + 5) := (pow_succ' 2 (t' + 4)).symm
            _ ≤ (n + 2) ^ (t' + 5) := Nat.pow_le_pow_left (by omega) _
        omega
      have h3 : (2 * t' + 10) ^ 2 ≤ ((n + 2) ^ (t' + 5)) ^ 2 := Nat.pow_le_pow_left h2 2
      rw [← pow_mul] at h3
      exact h1.trans (by simpa [show (t' + 5) * 2 = 2 * t' + 10 by ring] using h3)
    have hpoly_n : n * (5 * n * n + 5 * n + 8) + (n + 1) ^ 2 + 10 ≤ (n + 2) ^ 6 := by
      have h6 : (n + 2) ^ 6 = (n + 2) ^ 3 * (n + 2) ^ 3 := by ring
      have h3 : 8 ≤ (n + 2) ^ 3 := by
        have : (n + 2) ^ 3 = n * n * n + 6 * n * n + 12 * n + 8 := by ring
        omega
      have hlin : n * (5 * n * n + 5 * n + 8) + (n + 1) ^ 2 + 10 ≤ 8 * (n + 2) ^ 3 := by
        have hL : n * (5 * n * n + 5 * n + 8) + (n + 1) ^ 2 + 10 =
            5 * n ^ 3 + 6 * n ^ 2 + 10 * n + 11 := by ring
        have hR : 8 * (n + 2) ^ 3 = 8 * n ^ 3 + 48 * n ^ 2 + 96 * n + 64 := by ring
        omega
      exact hlin.trans (by rw [h6]; exact Nat.mul_le_mul_right _ h3)
    have hterm1 : (n + 1) ^ 2 + 10 * (K_heavy + 1) ^ 2 * (n + 1) ^ (K_heavy + 1) + 21 ≤
        (n + 2) ^ (3 * A₂ * L ^ 4 + 10) := by
      have h10 : 10 ≤ (n + 2) ^ 4 :=
        le_trans (by decide : 10 ≤ 2 ^ 4) (Nat.pow_le_pow_left (by omega) 4)
      have hm1 : 10 * (K_heavy + 1) ^ 2 * (n + 1) ^ (K_heavy + 1) ≤
          (n + 2) ^ 4 * (n + 2) ^ (2 * A₂ * L ^ 4 + 2) * (n + 2) ^ (A₂ * L ^ 4 + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul h10 hKh_pow) hpowKh1
      rw [← pow_add, ← pow_add] at hm1
      have hrest : (n + 1) ^ 2 + 21 ≤ (n + 2) ^ (3 * A₂ * L ^ 4 + 7) := by
        have h6 : (n + 1) ^ 2 + 21 ≤ (n + 2) ^ 6 := by
          have hsq : (n + 1) ^ 2 + 21 ≤ 8 * (n + 2) ^ 2 := by
            have hL : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
            have hR : 8 * (n + 2) ^ 2 = 8 * n ^ 2 + 32 * n + 32 := by ring
            omega
          have h4 : 8 ≤ (n + 2) ^ 4 :=
            le_trans (by decide : 8 ≤ 2 ^ 4) (Nat.pow_le_pow_left (by omega) 4)
          exact hsq.trans (by rw [show (n + 2) ^ 6 = (n + 2) ^ 4 * (n + 2) ^ 2 by rw [← pow_add]]
                              exact Nat.mul_le_mul_right _ h4)
        exact h6.trans (Nat.pow_le_pow_right (by omega) (by omega))
      have hcomb : (n + 2) ^ (3 * A₂ * L ^ 4 + 7) * 2 ≤ (n + 2) ^ (3 * A₂ * L ^ 4 + 10) := by
        rw [show (n + 2) ^ (3 * A₂ * L ^ 4 + 10) =
            (n + 2) ^ (3 * A₂ * L ^ 4 + 7) * (n + 2) ^ 3 by rw [← pow_add]]
        exact Nat.mul_le_mul_left _
          (le_trans (by decide : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega) 3))
      have heq_exp : 4 + (2 * A₂ * L ^ 4 + 2) + (A₂ * L ^ 4 + 1) = 3 * A₂ * L ^ 4 + 7 := by ring
      rw [heq_exp] at hm1; omega
    have hinner1 : (K_strata ^ 3 + 2) * (4 * t' ^ 2 + 16 * t' + 45) * (n + 3) ^ (t' + 3) ≤
        (n + 2) ^ (18 * A₁ * L + 4 * t' + 46) := by
      have h1 : K_strata ^ 3 + 2 ≤ (K_strata + 10) ^ 3 := by omega
      have hm := Nat.mul_le_mul (Nat.mul_le_mul (h1.trans hKs3_pow) ht'_coef) hpow_t'
      rw [← pow_add, ← pow_add] at hm
      exact hm.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hinner2 : (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 30) * (n + 3) ^ 4 ≤
        (n + 2) ^ (18 * A₁ * L + 38) := by
      have h1 : K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 30 ≤ (K_strata + 10) ^ 3 := by
        omega
      have hm := Nat.mul_le_mul (h1.trans hKs3_pow) hpow_4
      rw [← pow_add] at hm
      exact hm.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hinner3 : (K_strata ^ 3 + 10) * (n * (5 * n * n + 5 * n + 8) + (n + 1) ^ 2 + 10) ≤
        (n + 2) ^ (18 * A₁ * L + 36) := by
      have h1 : K_strata ^ 3 + 10 ≤ (K_strata + 10) ^ 3 := by omega
      have hm := Nat.mul_le_mul (h1.trans hKs3_pow) hpoly_n
      rw [← pow_add] at hm
      exact hm.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hterm2 : (n + 1) ^ K_heavy *
          ((K_strata ^ 3 + 2) * (4 * t' ^ 2 + 16 * t' + 45) * (n + 3) ^ (t' + 3) +
            (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 30) * (n + 3) ^ 4 +
            (K_strata ^ 3 + 10) * (n * (5 * n * n + 5 * n + 8) + (n + 1) ^ 2 + 10)) ≤
        (n + 2) ^ (A₂ * L ^ 4 + 18 * A₁ * L + 4 * t' + 50) := by
      have h2le : (n + 2) ^ (18 * A₁ * L + 38) ≤ (n + 2) ^ (18 * A₁ * L + 4 * t' + 46) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h3le : (n + 2) ^ (18 * A₁ * L + 36) ≤ (n + 2) ^ (18 * A₁ * L + 4 * t' + 46) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hsum3 : (K_strata ^ 3 + 2) * (4 * t' ^ 2 + 16 * t' + 45) * (n + 3) ^ (t' + 3) +
            (K_strata ^ 3 + 2 * K_strata ^ 2 + 10 * K_strata + 30) * (n + 3) ^ 4 +
            (K_strata ^ 3 + 10) * (n * (5 * n * n + 5 * n + 8) + (n + 1) ^ 2 + 10) ≤
          (n + 2) ^ (18 * A₁ * L + 4 * t' + 50) := by
        have hmul4 : (n + 2) ^ (18 * A₁ * L + 4 * t' + 46) * 4 ≤
            (n + 2) ^ (18 * A₁ * L + 4 * t' + 50) := by
          rw [show (n + 2) ^ (18 * A₁ * L + 4 * t' + 50) =
              (n + 2) ^ (18 * A₁ * L + 4 * t' + 46) * (n + 2) ^ 4 by rw [← pow_add]]
          exact Nat.mul_le_mul_left _
            (le_trans (by decide : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_left (by omega) 4))
        omega
      have hm := Nat.mul_le_mul hpowKh hsum3
      rw [← pow_add] at hm
      exact hm.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hE1 : 3 * A₂ * L ^ 4 + 10 ≤ M * L ^ 4 - 2 := by
      have h12 : 12 ≤ 12 * L ^ 4 := Nat.le_mul_of_pos_right 12 (by omega)
      have hM : (3 * A₂ + 12) * L ^ 4 ≤ M * L ^ 4 :=
        Nat.mul_le_mul_right (L ^ 4) (by dsimp only [M]; omega)
      have hex : (3 * A₂ + 12) * L ^ 4 = 3 * A₂ * L ^ 4 + 12 * L ^ 4 := by ring
      omega
    have hE2 : A₂ * L ^ 4 + 18 * A₁ * L + 4 * t' + 50 ≤ M * L ^ 4 - 2 := by
      have h18 : 18 * A₁ * L ≤ 18 * A₁ * L ^ 4 := Nat.mul_le_mul_left (18 * A₁) hL_pow
      have h4t : 4 * t' + 52 ≤ (4 * t' + 52) * L ^ 4 := Nat.le_mul_of_pos_right _ (by omega)
      have hM : (A₂ + 18 * A₁ + (4 * t' + 52)) * L ^ 4 ≤ M * L ^ 4 :=
        Nat.mul_le_mul_right (L ^ 4) (by dsimp only [M]; omega)
      have hex : (A₂ + 18 * A₁ + (4 * t' + 52)) * L ^ 4 =
          A₂ * L ^ 4 + 18 * A₁ * L ^ 4 + (4 * t' + 52) * L ^ 4 := by ring
      omega
    have ht1' := hterm1.trans (Nat.pow_le_pow_right (by omega) hE1)
    have ht2' := hterm2.trans (Nat.pow_le_pow_right (by omega) hE2)
    have h2mul : (n + 2) ^ (M * L ^ 4 - 2) * 2 ≤ (n + 2) ^ (M * L ^ 4) := by
      have hge2 : 2 ≤ M * L ^ 4 :=
        (by dsimp only [M]; omega : 2 ≤ M).trans (Nat.le_mul_of_pos_right M (by omega))
      rw [show (n + 2) ^ (M * L ^ 4) = (n + 2) ^ (M * L ^ 4 - 2) * (n + 2) ^ 2 by
        rw [← pow_add, Nat.sub_add_cancel hge2]]
      exact Nat.mul_le_mul_left _
        (le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    dsimp only [mwisNodeLocal]; omega

/-- `mwisTimeBound s t ε` is quasipolynomial in `n` (`main.tex:505-508`). -/
theorem isQuasipolyBound_mwisTimeBound {s t : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε0 : 0 < ε) :
    IsQuasipolyBound (mwisTimeBound s t ε) := by
  let t' := max t 4
  let A₁ : ℕ := Nat.ceil (((s + t' + 4 : ℕ) : ℝ) / ε) + 1
  let A₂ : ℕ := 1000 * t' * A₁ ^ 3 + 2
  let M : ℕ := 20 * A₂ + 100 * A₁ + 20 * t' + 200
  let c : ℕ := 64 * M * (s + 6) + 64
  rw [isQuasipolyBound_iff]
  refine ⟨c, 5, fun n ↦ ?_⟩
  set L : ℕ := Nat.log 2 (n + 2) + 1
  have hL1 : 1 ≤ L := by omega
  have hlog65 : natLog65 n ≤ 4 * L := by
    have := natLog65_le_log2 n
    omega
  set β := ε / ((s + t' + natLog65 n : ℕ) : ℝ)
  set γ := β ^ 3 / (1000 * (t' : ℝ))
  set K_heavy := heavyCoverBound n γ
  set K_strata := Nat.ceil (5 / β)
  set fuel := s + natLog65 n
  have hden_pos : (0 : ℝ) < ((s + t' + natLog65 n : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < s + t' + natLog65 n by omega)
  have hβ0 : 0 < β := div_pos hε0 hden_pos
  have hγ0 : 0 < γ := by
    have ht'pos : (0 : ℝ) < (t' : ℝ) := by exact_mod_cast (show 0 < t' by omega)
    positivity
  have hinvβ : β⁻¹ ≤ (A₁ : ℝ) * (L : ℝ) := by
    have hinv : β⁻¹ = ((s + t' + natLog65 n : ℕ) : ℝ) / ε := by
      dsimp only [β]; rw [inv_div]
    rw [hinv]
    have hnum : ((s + t' + natLog65 n : ℕ) : ℝ) ≤ ((s + t' + 4 : ℕ) : ℝ) * (L : ℝ) := by
      have : s + t' + natLog65 n ≤ (s + t' + 4) * L := by nlinarith
      exact_mod_cast this
    have hdiv : ((s + t' + natLog65 n : ℕ) : ℝ) / ε ≤
        (((s + t' + 4 : ℕ) : ℝ) / ε) * (L : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum (le_of_lt hε0)
    have hA1 : ((s + t' + 4 : ℕ) : ℝ) / ε ≤ (A₁ : ℝ) := by
      have hceil := Nat.le_ceil (((s + t' + 4 : ℕ) : ℝ) / ε)
      dsimp only [A₁]; push_cast at hceil ⊢; linarith
    exact hdiv.trans (mul_le_mul_of_nonneg_right hA1 (by positivity))
  have hKs_le : K_strata ≤ 6 * A₁ * L := by
    have h5 : 5 / β ≤ ((5 * A₁ * L : ℕ) : ℝ) := by
      rw [div_eq_mul_inv]; push_cast
      have := mul_le_mul_of_nonneg_left hinvβ (by norm_num : (0 : ℝ) ≤ 5)
      linarith
    have hceil : K_strata ≤ 5 * A₁ * L := Nat.ceil_le.mpr h5
    have h56 : 5 * A₁ * L ≤ 6 * A₁ * L :=
      Nat.mul_le_mul_right L (Nat.mul_le_mul_right A₁ (by omega))
    omega
  have hKh_le : K_heavy ≤ A₂ * L ^ 4 := by
    have hinvγ : γ⁻¹ ≤ ((1000 * t' * A₁ ^ 3 * L ^ 3 : ℕ) : ℝ) := by
      have h1 : γ⁻¹ = (1000 * (t' : ℝ)) * β⁻¹ ^ 3 := by
        dsimp only [γ]; field_simp
      rw [h1]
      have hpow : β⁻¹ ^ 3 ≤ ((A₁ : ℝ) * (L : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hβ0)) hinvβ 3
      have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 1000 * (t' : ℝ))
      push_cast
      linarith [show 1000 * (t' : ℝ) * ((A₁ : ℝ) * (L : ℝ)) ^ 3 =
        1000 * (t' : ℝ) * (A₁ : ℝ) ^ 3 * (L : ℝ) ^ 3 by ring]
    have hceilγ : Nat.ceil γ⁻¹ ≤ 1000 * t' * A₁ ^ 3 * L ^ 3 := Nat.ceil_le.mpr hinvγ
    have hhb : K_heavy ≤ Nat.ceil γ⁻¹ * L + 1 := heavyCoverBound_le_natLog2 n hγ0
    have hprod : Nat.ceil γ⁻¹ * L ≤ 1000 * t' * A₁ ^ 3 * L ^ 4 := by
      calc Nat.ceil γ⁻¹ * L ≤ (1000 * t' * A₁ ^ 3 * L ^ 3) * L := Nat.mul_le_mul_right L hceilγ
        _ = 1000 * t' * A₁ ^ 3 * L ^ 4 := by ring
    have hL4_ge1 : 1 ≤ L ^ 4 := Nat.one_le_pow 4 L hL1
    have hA2_exp : A₂ * L ^ 4 = 1000 * t' * A₁ ^ 3 * L ^ 4 + 2 * L ^ 4 := by
      dsimp only [A₂]; ring
    omega
  have hfuel_le : fuel ≤ (s + 4) * L := by
    have hs1 : s ≤ s * L := Nat.le_mul_of_pos_right s (by omega)
    have hex : (s + 4) * L = s * L + 4 * L := by ring
    dsimp only [fuel]; omega
  obtain ⟨hB_le, hW_le⟩ := mwisNode_le_pow (n := n) (t' := t') hL1 hKs_le hKh_le
  have hmain : mwisTimeBound s t ε n ≤ (n + 2) ^ (M * (s + 5) * L ^ 5 + 2) := by
    have htb : mwisTimeBound s t ε n =
        1 + (mwisNodeBranch n K_heavy K_strata) ^ fuel *
          (mwisNodeLocal n t' K_heavy K_strata + 1) := rfl
    rw [htb]
    have hBf : (mwisNodeBranch n K_heavy K_strata) ^ fuel ≤
        (n + 2) ^ (M * L ^ 4 * ((s + 4) * L)) := by
      calc (mwisNodeBranch n K_heavy K_strata) ^ fuel
          ≤ ((n + 2) ^ (M * L ^ 4)) ^ fuel := Nat.pow_le_pow_left hB_le fuel
        _ = (n + 2) ^ (M * L ^ 4 * fuel) := (pow_mul _ _ _).symm
        _ ≤ (n + 2) ^ (M * L ^ 4 * ((s + 4) * L)) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hfuel_le)
    have hprod := Nat.mul_le_mul hBf hW_le
    rw [← pow_add] at hprod
    have hexp : M * L ^ 4 * ((s + 4) * L) + M * L ^ 4 ≤ M * (s + 5) * L ^ 5 := by
      have hL45 : L ^ 4 ≤ L ^ 5 := by
        calc L ^ 4 = L ^ 4 * 1 := (mul_one _).symm
          _ ≤ L ^ 4 * L := Nat.mul_le_mul_left _ hL1
          _ = L ^ 5 := by ring
      have heq : M * L ^ 4 * ((s + 4) * L) = M * (s + 4) * L ^ 5 := by ring
      have heq2 : M * (s + 5) * L ^ 5 = M * (s + 4) * L ^ 5 + M * L ^ 5 := by ring
      have hMle : M * L ^ 4 ≤ M * L ^ 5 := Nat.mul_le_mul_left M hL45
      omega
    have hprod' := hprod.trans (Nat.pow_le_pow_right (by omega) hexp)
    have hge1 : 1 ≤ (n + 2) ^ (M * (s + 5) * L ^ 5) := Nat.one_le_pow _ _ (by omega)
    have hmul2 : (n + 2) ^ (M * (s + 5) * L ^ 5) * 2 ≤ (n + 2) ^ (M * (s + 5) * L ^ 5 + 2) := by
      have : (n + 2) ^ (M * (s + 5) * L ^ 5 + 2) =
          (n + 2) ^ (M * (s + 5) * L ^ 5) * (n + 2) ^ 2 := by rw [← pow_add]
      have h2sq : 2 ≤ (n + 2) ^ 2 := by
        have : 2 ^ 2 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      rw [this]; exact Nat.mul_le_mul_left _ h2sq
    omega
  have hL5 : L ^ 5 ≤ 32 * (Nat.log 2 (n + 2)) ^ 5 + 32 := by
    by_cases h0 : Nat.log 2 (n + 2) = 0
    · simp [L, h0]
    · have h1 : 1 ≤ Nat.log 2 (n + 2) := by omega
      have h2 : L ≤ 2 * Nat.log 2 (n + 2) := by omega
      calc L ^ 5 ≤ (2 * Nat.log 2 (n + 2)) ^ 5 := Nat.pow_le_pow_left h2 5
        _ = 32 * (Nat.log 2 (n + 2)) ^ 5 := by ring
        _ ≤ 32 * (Nat.log 2 (n + 2)) ^ 5 + 32 := by omega
  have hfinal_exp : M * (s + 5) * L ^ 5 + 2 ≤ c * (Nat.log 2 (n + 2)) ^ 5 + c := by
    have h1 : M * (s + 5) * L ^ 5 ≤ M * (s + 5) * (32 * (Nat.log 2 (n + 2)) ^ 5 + 32) :=
      Nat.mul_le_mul_left _ hL5
    have h2 : M * (s + 5) * (32 * (Nat.log 2 (n + 2)) ^ 5 + 32) =
        32 * M * (s + 5) * (Nat.log 2 (n + 2)) ^ 5 + 32 * M * (s + 5) := by ring
    have hc_eq : c = 32 * M * (s + 5) + (32 * M * (s + 5) + 64 * M + 64) := by
      dsimp only [c]; ring
    have h3 : 32 * M * (s + 5) ≤ c := hc_eq ▸ Nat.le_add_right _ _
    have h3' : 32 * M * (s + 5) + 2 ≤ c := by
      rw [hc_eq]
      exact Nat.add_le_add_left (Nat.le_trans (by decide : 2 ≤ 64) (Nat.le_add_left 64 _)) _
    have h4 : 32 * M * (s + 5) * (Nat.log 2 (n + 2)) ^ 5 ≤ c * (Nat.log 2 (n + 2)) ^ 5 :=
      Nat.mul_le_mul_right _ h3
    calc M * (s + 5) * L ^ 5 + 2
        ≤ (32 * M * (s + 5) * (Nat.log 2 (n + 2)) ^ 5 + 32 * M * (s + 5)) + 2 :=
          Nat.add_le_add_right (h2 ▸ h1) 2
      _ = 32 * M * (s + 5) * (Nat.log 2 (n + 2)) ^ 5 + (32 * M * (s + 5) + 2) := Nat.add_assoc _ _ _
      _ ≤ c * (Nat.log 2 (n + 2)) ^ 5 + c := Nat.add_le_add h4 h3'
  exact hmain.trans (Nat.pow_le_pow_right (by omega) hfinal_exp)

/-- **Theorem 1 (`thm:mwis`, `main.tex:349-356`)**: For every positive integers `s, t` and every
`ε ∈ (0, 1)`, there is a quasipolynomial-time algorithm (`mwisQPTAS`) that, given any finite
vertex-weighted graph `(G, w)` (`w ≥ 0`, with adjacency-list representation `rep`), returns either:
* an induced minor model of `s C_t` in `G`, or
* an independent set `I` in `G` of weight at least `(1 - ε) * maxIndepWeight G w`. -/
theorem theorem_mwis (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ T : ℕ → ℕ, IsQuasipolyBound T ∧
      ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (rep : AdjListRep G) (w : V → ℝ), (∀ v, 0 ≤ w v) →
        let res := mwisQPTAS rep w s t ht ε
        res.time ≤ T (Fintype.card V) ∧
        match res.ret with
        | .minorModel B => IsInducedMinorModel (sFoldCycle s t) G B
        | .indepSet I =>
          G.IsIndepSet (I : Set V) ∧ (1 - ε) * maxIndepWeight G w ≤ vertexSetWeight w I := by
  refine ⟨mwisTimeBound s t ε, isQuasipolyBound_mwisTimeBound hs hε0, ?_⟩
  intro V _ _ G _ rep w hw
  set n := Fintype.card V
  set t' := max t 4
  set β := ε / ((s + t' + natLog65 n : ℕ) : ℝ)
  set γ := β ^ 3 / (1000 * (t' : ℝ))
  set K_strata := Nat.ceil (5 / β)
  set fuel := s + natLog65 n
  have ht' : 4 ≤ t' := le_max_right t 4
  have htt' : t ≤ t' := le_max_left t 4
  have hden5 : (5 : ℝ) ≤ ((s + t' + natLog65 n : ℕ) : ℝ) := by
    exact_mod_cast (show 5 ≤ s + t' + natLog65 n by omega)
  have hβ0 : 0 < β := div_pos hε0 (by linarith)
  have hβ5 : β ≤ 1 / 5 := by
    dsimp only [β]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hrec := mwisRec_spec rep hw ht' hβ0 hβ5 fuel Finset.univ s (by
    simp only [Finset.card_univ]; exact le_rfl)
  obtain ⟨hrec_t, hrec_spec⟩ := hrec
  simp only [mwisQPTAS, charge_ret, charge_time, seqM_ret, seqM_time]
  refine ⟨?_, ?_⟩
  · dsimp only [mwisTimeBound]
    cases hres : (mwisRec rep w t' γ K_strata fuel Finset.univ s).ret with
    | inr I =>
      dsimp only
      exact Nat.add_le_add_left hrec_t 1
    | inl holes =>
      dsimp only
      split_ifs <;> exact Nat.add_le_add_left hrec_t 1
  · cases hres : (mwisRec rep w t' γ K_strata fuel Finset.univ s).ret with
    | inr I =>
      rw [hres] at hrec_spec
      obtain ⟨_, hI_indep, hI_w⟩ := hrec_spec
      refine ⟨hI_indep, ?_⟩
      -- Convert `maxIndepWeight (G.induce univ)` to `maxIndepWeight G w`.
      have hmax_eq : maxIndepWeight G w ≤
          maxIndepWeight (G.induce ((Finset.univ : Finset V) : Set V)) (w ∘ Subtype.val) := by
        obtain ⟨Iopt, hIopt_indep, hIopt_opt⟩ := exists_maxIndepWeight G w
        let f : { v // v ∈ Iopt } → ↥((Finset.univ : Finset V) : Set V) :=
          fun v ↦ ⟨v.1, Finset.mem_coe.mpr (Finset.mem_univ v.1)⟩
        let IoptU : Finset ↥((Finset.univ : Finset V) : Set V) := Iopt.attach.image f
        have hIoptU_indep : (G.induce ((Finset.univ : Finset V) : Set V)).IsIndepSet
            (IoptU : Set ↥((Finset.univ : Finset V) : Set V)) := by
          intro a ha b hb hne hadj
          rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨va, _, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hb) with ⟨vb, _, rfl⟩
          exact hIopt_indep va.2 vb.2 (fun h ↦ hne (Subtype.ext h)) hadj
        have hIoptU_w : vertexSetWeight (w ∘ Subtype.val) IoptU = vertexSetWeight w Iopt := by
          dsimp only [IoptU]
          rw [vertexSetWeight_image (f := f) (fun a _ b _ h ↦
            Subtype.ext (congrArg (fun x : ↥((Finset.univ : Finset V) : Set V) ↦ x.1) h))]
          exact vertexSetWeight_attach w Iopt
        rw [← hIopt_opt, ← hIoptU_w]
        exact vertexSetWeight_le_maxIndepWeight hIoptU_indep
      have hmax_nn : 0 ≤ maxIndepWeight G w := by
        have h0 : vertexSetWeight w (∅ : Finset V) ≤ maxIndepWeight G w :=
          vertexSetWeight_le_maxIndepWeight (by simp [SimpleGraph.IsIndepSet])
        simpa [vertexSetWeight_empty] using h0
      -- Bernoulli: `1 - ε ≤ 1 - fuel * β ≤ (1 - β) ^ fuel`!
      have hbern : 1 - (fuel : ℝ) * β ≤ (1 - β) ^ fuel := by
        have h1 : (-2 : ℝ) ≤ -β := by linarith
        simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow h1 fuel
      have hfuelβ : (fuel : ℝ) * β ≤ ε := by
        dsimp only [fuel, β]
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        have hle : ((s + natLog65 n : ℕ) : ℝ) ≤ ((s + t' + natLog65 n : ℕ) : ℝ) := by
          exact_mod_cast (show s + natLog65 n ≤ s + t' + natLog65 n by omega)
        nlinarith
      have h1ε_le : 1 - ε ≤ (1 - β) ^ fuel := by linarith
      have h1β_nn : 0 ≤ (1 - β) ^ fuel := pow_nonneg (by linarith) _
      rw [Finset.card_univ] at hI_w
      calc (1 - ε) * maxIndepWeight G w
          ≤ (1 - β) ^ fuel * maxIndepWeight G w := mul_le_mul_of_nonneg_right h1ε_le hmax_nn
        _ ≤ (1 - β) ^ fuel *
              maxIndepWeight (G.induce ((Finset.univ : Finset V) : Set V)) (w ∘ Subtype.val) :=
            mul_le_mul_of_nonneg_left hmax_eq h1β_nn
        _ ≤ vertexSetWeight w I := hI_w
    | inl holes =>
      rw [hres] at hrec_spec
      obtain ⟨hlen_s, hdisj⟩ := hrec_spec
      obtain ⟨hlen_t, hmodel⟩ := isInducedMinorModel_modelOfHoleList ht htt' hdisj hlen_s
      dsimp only; split_ifs; exact hmodel

end MWIS

end Papers.arxiv_2602_18317

end
