module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalev Ben-David, M. H. Ebtehaj, "Faux
   Determinism", lipics-ccc-2026-39, DOI: https://doi.org/10.4230/LIPIcs.CCC.2026.39. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2026_39.Defs
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Papers.lipics_ccc_2026_39.PseudoDetAmplification

/-!
# Basic Observations on Faux Determinism (Lemmas 1–4)

This module formalizes the four basic observations from Section 1.1 of
Shalev Ben-David and M. H. Ebtehaj, *Faux Determinism* (LIPIcs CCC 2026,
DOI `10.4230/LIPIcs.CCC.2026.39`), together with non-vacuity witnesses for the
faux-deterministic complexity classes defined in `Papers.lipics_ccc_2026_39.Defs`.

## Main results

- `isRandSolver_of_isFauxDet`, `inFBPP_of_inFauxP`: Lemma 1 — every faux-deterministic algorithm
  is a randomized algorithm (`FauxP ⊆ FBPP`).
- `findOneRandSampler`, `findOneSamplerAdversary`, `lemma_2_rand_not_fauxDet`: Lemma 2 — the
  random-sampling algorithm for `FIND1` has error `2^{-k}` in `k` queries but is refuted with
  probability `1` by a `k`-query deterministic adversary.
- `notAllWrongParityRel`, `lemma_3_zero_query_rand`, `lemma_3_one_query_refutation`,
  `lemma_3_asymptotic`: Lemma 3 — a non-verifiable (`¬ InFNP`) search problem solvable with `0`
  randomized queries and error `2^{-c}` that cannot be solved in `FauxP` (`FBPP \ (FNP ∪ FauxP)`).
- `isFauxDet_of_isPseudoDetSolver`, `inFauxP_of_negl_pseudoDet`, `inFauxP_of_inPseudoP`:
  Lemma 4 — any pseudodeterministic algorithm with negligible failure probability is
  faux-deterministic, and majority-vote amplification gives `PseudoP ⊆ FauxP`.
- `exists_nontrivial_isFauxDet`, `exists_nontrivial_isQuantumFauxDet`,
  `exists_nontrivial_hasVerifierDepth_and_randSolver`, `exists_nontrivial_inFauxP_and_inQFauxP`:
  non-degenerate witnesses on concrete instances.
-/

public section

namespace Papers.lipics_ccc_2026_39

open Cslib Cslib.BitString Cslib.Quantum QueryComplexity

/-! ### Private utility lemmas -/

private def pickLeaf {I O : Type*} : DTree I Bool O → O
  | .leaf o => o
  | .node _ k => pickLeaf (k false)

private lemma nonempty_of_randDTree {I O : Type*} (𝒯 : RandDTree I Bool O) : Nonempty O := by
  obtain ⟨T, _⟩ := 𝒯.dist.support_nonempty
  exact ⟨pickLeaf T⟩

private lemma pmf_toOuterMeasure_le_one {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≤ 1 :=
  (p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq
    (by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe])

private lemma pmf_toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one p s)

private lemma summable_pmf_toReal {α : Type*} (p : PMF α) :
    Summable fun a => (p a).toReal :=
  ENNReal.summable_toReal (by simp [PMF.tsum_coe])

private lemma tsum_pmf_toReal {α : Type*} (p : PMF α) :
    ∑' a, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a => p.apply_ne_top a), PMF.tsum_coe, ENNReal.toReal_one]

private lemma pmf_toOuterMeasure_toReal_eq_tsum {α : Type*} (p : PMF α) (s : Set α) :
    (p.toOuterMeasure s).toReal =
      ∑' a, by classical exact if a ∈ s then (p a).toReal else 0 := by
  classical
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq]
  · congr 1
    ext a
    by_cases ha : a ∈ s
    · simp [ha]
    · simp [ha]
  · intro a
    by_cases ha : a ∈ s
    · simpa [Set.indicator_of_mem ha] using p.apply_ne_top a
    · simp [Set.indicator_of_notMem ha]

private noncomputable def uniformPMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ : α => (Fintype.card α : ENNReal)⁻¹) (by
    have hpos : (Fintype.card α : ENNReal) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hpos (ENNReal.natCast_ne_top _))

private lemma uniformPMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformPMF α a = (Fintype.card α : ENNReal)⁻¹ := by
  simp [uniformPMF]

private lemma mem_dom_of_mem_queriedSet {n : ℕ} {O : Type*} {R : SearchRel n O}
    {A : DTree (BitString n) O (BitString n)} (hdom : AdversaryQueriesInDom R A)
    (f : BitString n → O) {z : BitString n} (hz : z ∈ A.queriedSet f) :
    z ∈ R.dom := by
  induction hdom with
  | leaf x => simp [DTree.queriedSet_leaf] at hz
  | node x hx k _ ih =>
    simp only [DTree.queriedSet_node, Finset.mem_insert] at hz
    rcases hz with rfl | hz'
    · exact hx
    · exact ih (f x) hz'

/-! ### Lemma 1: Faux-deterministic algorithms are randomized algorithms -/

/-- Lemma 1 (quantitative): every `(q, ε)`-faux-deterministic algorithm with `0 < q` is an
`ε`-error randomized solver (via the `0`-query adversary that outputs `x` directly). -/
theorem isRandSolver_of_isFauxDet {n : ℕ} {O : Type*} {R : SearchRel n O} {q ε : ℝ}
    {𝒯 : RandDTree (Fin n) Bool O} (hq : 0 < q) (h : IsFauxDet R q ε 𝒯) :
    IsRandSolver R ε 𝒯 := by
  rw [isRandSolver_iff]
  rw [isFauxDet_iff] at h
  intro x hx
  have hdom : AdversaryQueriesInDom R (DTree.leaf x) := .leaf x
  have hcost : ∀ f : BitString n → O, ((DTree.leaf x).cost f : ℝ) < q := by
    intro f
    simpa [DTree.cost_leaf] using hq
  have hadv := h (DTree.leaf x) hdom hcost
  have hset :
      { T : DTree (Fin n) Bool O | IsAdversarialInput R T ((DTree.leaf x).eval T.eval) } =
        { T : DTree (Fin n) Bool O | ¬ R x (T.eval x) } := by
    ext T
    simp [isAdversarialInput_iff, DTree.eval_leaf, hx]
  rw [advSuccessProb_eq, hset] at hadv
  simpa [RandDTree.errorProb_def] using hadv

/-- Lemma 1 (asymptotic): `FauxP ⊆ FBPP` in the query model. -/
theorem inFBPP_of_inFauxP {O : ℕ → Type*} {S : SearchFamily O} (h : InFauxP S) :
    InFBPP S := by
  rw [inFauxP_iff] at h
  rw [inFBPP_iff]
  obtain ⟨d, 𝒯, hd, hdepth, hfaux⟩ := h
  have hpoly1 : IsPoly (fun _ => (1 : ℝ)) :=
    isPoly_iff.mpr ⟨1, 0, zero_le_one, Filter.Eventually.of_forall fun _ => by simp⟩
  obtain ⟨ε, hε_negl, hε_faux⟩ := hfaux (fun _ => (1 : ℝ)) hpoly1
  rw [isNegligible_iff] at hε_negl
  have hε_small : ∀ᶠ n : ℕ in Filter.atTop, ε n ≤ (1 / 3 : ℝ) := by
    filter_upwards [hε_negl 1, Filter.eventually_ge_atTop 3] with n hn hn3
    have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    calc
      ε n ≤ (n : ℝ) ^ (-(1 : ℤ)) := hn
      _ = (n : ℝ)⁻¹ := by simp
      _ ≤ (3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h3n
      _ = 1 / 3 := by norm_num
  have hev : ∀ᶠ n : ℕ in Filter.atTop, IsFauxDet (S n) 1 (ε n) (𝒯 n) ∧ ε n ≤ 1 / 3 :=
    hε_faux.and hε_small
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  classical
  let T_det : ∀ n : ℕ, DTree (Fin n) Bool (O n) := fun n =>
    let o₀ : O n := Classical.choice (nonempty_of_randDTree (𝒯 n))
    DTree.ofAllQueries (fun x : BitString n =>
      if hx : x ∈ (S n).dom then Classical.choose (mem_dom_iff.mp hx) else o₀)
  refine ⟨fun n => if n < N₀ then max (d n) n else d n,
    fun n => if n < N₀ then RandDTree.ofDTree (T_det n) else 𝒯 n, ?_, ?_⟩
  · rw [isPolyLog_iff] at hd ⊢
    obtain ⟨C, k, hC, hd_ev⟩ := hd
    refine ⟨C, k, hC, ?_⟩
    filter_upwards [hd_ev, Filter.eventually_ge_atTop N₀] with n hn hge
    have hnot : ¬ n < N₀ := not_lt.mpr hge
    simpa [hnot] using hn
  · intro n
    by_cases hlt : n < N₀
    · simp only [hlt, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [RandDTree.maxDepth_ofDTree]
        exact (DTree.depth_ofAllQueries_le _).trans (by simp)
      · rw [isRandSolver_iff]
        intro x hx
        have hvalid : S n x ((T_det n).eval x) := by
          dsimp only [T_det]
          rw [DTree.eval_ofAllQueries]
          simp only [hx, ↓reduceDIte]
          exact Classical.choose_spec (mem_dom_iff.mp hx)
        rw [RandDTree.errorProb_ofDTree]
        simp [hvalid]
    · simp only [hlt, ↓reduceIte]
      have hge : N₀ ≤ n := not_lt.mp hlt
      obtain ⟨hf, hε⟩ := hN₀ n hge
      refine ⟨hdepth n, ?_⟩
      rw [isRandSolver_iff]
      intro x hx
      exact (isRandSolver_iff.mp (isRandSolver_of_isFauxDet zero_lt_one hf) x hx).trans hε

/-! ### Lemma 2: Random sampling for `FIND1` is not faux-deterministic -/

/-- Deterministic decision tree that queries coordinates from `l` in order, returning the first
coordinate holding `true`, or `fallback` if all queried coordinates hold `false`. -/
def findOneListTree {n : ℕ} (fallback : Fin n) : List (Fin n) → DTree (Fin n) Bool (Fin n)
  | [] => DTree.leaf fallback
  | i :: rest => DTree.node i (fun b => if b then DTree.leaf i else findOneListTree fallback rest)

private lemma depth_findOneListTree_le {n : ℕ} (fallback : Fin n) (l : List (Fin n)) :
    (findOneListTree fallback l).depth ≤ l.length := by
  induction l with
  | nil => simp [findOneListTree, DTree.depth_leaf]
  | cons i rest ih =>
    simp only [findOneListTree, DTree.depth_node, List.length_cons]
    have hsup : (Finset.univ.sup fun b : Bool =>
        (if b then DTree.leaf i else findOneListTree fallback rest).depth) ≤ rest.length := by
      refine Finset.sup_le fun b _ => ?_
      cases b
      · simpa using ih
      · simp [DTree.depth_leaf]
    omega

private lemma eval_findOneListTree_true {n : ℕ} (fallback : Fin n) (l : List (Fin n))
    (x : BitString n) (hex : ∃ i ∈ l, x i = true) :
    x ((findOneListTree fallback l).eval x) = true := by
  induction l with
  | nil =>
    obtain ⟨_, hi, _⟩ := hex
    simp at hi
  | cons i rest ih =>
    simp only [findOneListTree, DTree.eval_node]
    cases hxi : x i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih
      obtain ⟨j, hj, hxj⟩ := hex
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hj'
      · simp [hxi] at hxj
      · exact ⟨j, hj', hxj⟩
    · simp [DTree.eval_leaf, hxi]

private lemma eval_findOneListTree_all_false {n : ℕ} (fallback : Fin n) (l : List (Fin n))
    (x : BitString n) (hfalse : ∀ i ∈ l, x i = false) :
    (findOneListTree fallback l).eval x = fallback := by
  induction l with
  | nil => simp [findOneListTree, DTree.eval_leaf]
  | cons i rest ih =>
    have hxi : x i = false := hfalse i List.mem_cons_self
    simp only [findOneListTree, DTree.eval_node, hxi, Bool.false_eq_true, ↓reduceIte]
    exact ih fun j hj => hfalse j (List.mem_cons_of_mem i hj)

private lemma eval_findOneListTree_first_true {n : ℕ} (fallback : Fin n)
    (l₁ : List (Fin n)) (i : Fin n) (l₂ : List (Fin n)) (x : BitString n)
    (h₁ : ∀ j ∈ l₁, x j = false) (hi : x i = true) :
    (findOneListTree fallback (l₁ ++ i :: l₂)).eval x = i := by
  induction l₁ with
  | nil => simp [findOneListTree, DTree.eval_node, hi, DTree.eval_leaf]
  | cons a rest ih =>
    have ha : x a = false := h₁ a List.mem_cons_self
    simp only [List.cons_append, findOneListTree, DTree.eval_node, ha, Bool.false_eq_true,
      ↓reduceIte]
    exact ih fun j hj => h₁ j (List.mem_cons_of_mem a hj)

/-- Decision tree associated with a sampled `k`-tuple `v : Fin k → Fin n` of positions: queries
`v 0, …, v (k-1)` in order, outputs the first `1` found, or `v 0` (or `0` when `k = 0`) if none. -/
def findOneTupleTree {n k : ℕ} [NeZero n] (v : Fin k → Fin n) : DTree (Fin n) Bool (Fin n) :=
  findOneListTree (if hk : 0 < k then v ⟨0, hk⟩ else 0) (List.ofFn v)

private lemma depth_findOneTupleTree_le {n k : ℕ} [NeZero n] (v : Fin k → Fin n) :
    (findOneTupleTree v).depth ≤ k := by
  simpa [findOneTupleTree, List.length_ofFn] using depth_findOneListTree_le _ (List.ofFn v)

/-- The `k`-query random-sampling algorithm for `FIND1_n` (Lemma 2): samples `k` coordinates
independently and uniformly from `Fin n` and queries them via `findOneTupleTree`. -/
noncomputable def findOneRandSampler (n k : ℕ) [NeZero n] : RandDTree (Fin n) Bool (Fin n) where
  dist := (uniformPMF (Fin k → Fin n)).map findOneTupleTree
  bddDepth := ⟨k, by
    rintro d ⟨T, hT, rfl⟩
    rw [PMF.support_map] at hT
    obtain ⟨v, _, rfl⟩ := hT
    exact depth_findOneTupleTree_le v⟩

lemma maxDepth_findOneRandSampler_le (n k : ℕ) [NeZero n] :
    (findOneRandSampler n k).maxDepth ≤ k := by
  rw [RandDTree.maxDepth_le_iff]
  intro T hT
  simp only [findOneRandSampler, PMF.support_map, Set.mem_image] at hT
  obtain ⟨v, _, rfl⟩ := hT
  exact depth_findOneTupleTree_le v

/-- `findOneRandSampler n k` solves `FIND1_n` with error at most `(1 / 2) ^ k`. -/
theorem isRandSolver_findOneRandSampler (n k : ℕ) [NeZero n] :
    IsRandSolver (findOneRel n) ((1 / 2 : ℝ) ^ k) (findOneRandSampler n k) := by
  rw [isRandSolver_iff]
  intro x hx
  have hn_pos : 0 < n := NeZero.pos n
  have hwt : n ≤ 2 * BitString.weight x := (mem_dom_findOneRel_iff hn_pos).mp hx
  rw [RandDTree.errorProb_def]
  dsimp only [findOneRandSampler]
  rw [PMF.toOuterMeasure_map_apply]
  let S : Set (Fin k → Fin n) := { v | ∀ j : Fin k, x (v j) = false }
  have hsub : findOneTupleTree ⁻¹' { T : DTree (Fin n) Bool (Fin n) |
      ¬ findOneRel n x (T.eval x) } ⊆ S := by
    intro v hv j
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, findOneRel_iff, hwt, true_and] at hv
    by_contra hne
    have htrue : x (v j) = true := by cases h : x (v j) <;> simp_all
    have hmem : v j ∈ List.ofFn v := List.mem_ofFn.mpr ⟨j, rfl⟩
    exact hv (eval_findOneListTree_true _ (List.ofFn v) x ⟨v j, hmem, htrue⟩)
  have hmono :
      ((uniformPMF (Fin k → Fin n)).toOuterMeasure
        (findOneTupleTree ⁻¹' { T | ¬ findOneRel n x (T.eval x) })).toReal ≤
      ((uniformPMF (Fin k → Fin n)).toOuterMeasure S).toReal :=
    ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top _ _)
      ((uniformPMF _).toOuterMeasure.mono hsub)
  refine hmono.trans ?_
  classical
  have hmeas :
      ((uniformPMF (Fin k → Fin n)).toOuterMeasure S).toReal =
        ((Finset.univ.filter fun v : Fin k → Fin n => ∀ j, x (v j) = false).card : ℝ) /
          (Fintype.card (Fin k → Fin n) : ℝ) := by
    rw [pmf_toOuterMeasure_toReal_eq_tsum, tsum_fintype]
    simp only [Set.mem_ofPred_eq, uniformPMF_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul,
      div_eq_mul_inv, mul_zero, add_zero, S]
  rw [hmeas]
  have hcard_eq :
      (Finset.univ.filter fun v : Fin k → Fin n => ∀ j, x (v j) = false).card =
        (Finset.univ.filter fun i : Fin n => x i = false).card ^ k := by
    let e : { v : Fin k → Fin n // ∀ j, x (v j) = false } ≃
        (Fin k → { i : Fin n // x i = false }) :=
      { toFun := fun ⟨v, hv⟩ j => ⟨v j, hv j⟩
        invFun := fun g => ⟨fun j => (g j).1, fun j => (g j).2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    calc
      (Finset.univ.filter fun v : Fin k → Fin n => ∀ j, x (v j) = false).card
          = Fintype.card { v : Fin k → Fin n // ∀ j, x (v j) = false } :=
            (Fintype.card_subtype _).symm
      _ = Fintype.card (Fin k → { i : Fin n // x i = false }) := Fintype.card_congr e
      _ = (Fintype.card { i : Fin n // x i = false }) ^ k := by
            simp [Fintype.card_fin]
      _ = (Finset.univ.filter fun i : Fin n => x i = false).card ^ k := by
            rw [Fintype.card_subtype]
  have hzeros :
      (Finset.univ.filter fun i : Fin n => x i = false).card + BitString.weight x = n := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun i => x i = true)
    have hneg : (Finset.univ.filter fun i : Fin n => ¬ x i = true) =
        Finset.univ.filter fun i : Fin n => x i = false := by
      ext i; simp
    rw [hneg, Finset.card_fin] at hpart
    rw [BitString.weight]
    omega
  rw [hcard_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [← div_pow]
  have hbase : ((Finset.univ.filter fun i : Fin n => x i = false).card : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    have hn_real : (0 : ℝ) < (n : ℝ) := by positivity
    rw [div_le_div_iff₀ hn_real (by norm_num : (0 : ℝ) < 2)]
    have hle : 2 * (Finset.univ.filter fun i : Fin n => x i = false).card ≤ n := by omega
    have hle_real : (2 * (Finset.univ.filter fun i : Fin n => x i = false).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hle
    linarith
  exact pow_le_pow_left₀ (by positivity) hbase k

/-- Adaptive `rem`-step adversary starting from `x`: queries the oracle on the current string and
flips the returned coordinate to `false`. -/
def findOneAdversaryAux (n : ℕ) :
    ℕ → BitString n → DTree (BitString n) (Fin n) (BitString n)
  | 0, x => DTree.leaf x
  | rem + 1, x =>
    DTree.node x fun i => findOneAdversaryAux n rem (Function.update x i false)

/-- Explicit `k`-query deterministic adversary refuting `findOneRandSampler n k` (Lemma 2). -/
def findOneSamplerAdversary (n k : ℕ) : DTree (BitString n) (Fin n) (BitString n) :=
  findOneAdversaryAux n k (fun _ => true)

private lemma weight_update_false_ge {n : ℕ} (x : BitString n) (i : Fin n) :
    BitString.weight x ≤ BitString.weight (Function.update x i false) + 1 := by
  have hsub : (Finset.univ.filter fun j : Fin n => x j = true) ⊆
      insert i (Finset.univ.filter fun j : Fin n => Function.update x i false j = true) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_cases hji : j = i
    · subst hji
      exact Finset.mem_insert_self j _
    · exact Finset.mem_insert_of_mem (by simp [Function.update_of_ne hji, hj])
  calc
    BitString.weight x
        ≤ (insert i (Finset.univ.filter fun j : Fin n =>
            Function.update x i false j = true)).card := Finset.card_le_card hsub
    _ ≤ BitString.weight (Function.update x i false) + 1 := Finset.card_insert_le _ _

private lemma adversaryQueriesInDom_findOneAdversaryAux {n : ℕ} (hn : 0 < n) :
    ∀ (rem : ℕ) (x : BitString n), n + 2 * rem ≤ 2 * BitString.weight x →
      AdversaryQueriesInDom (findOneRel n) (findOneAdversaryAux n rem x)
  | 0, x, _ => .leaf x
  | rem + 1, x, hw => by
    refine .node x ((mem_dom_findOneRel_iff hn).mpr (by omega)) _ fun i => ?_
    apply adversaryQueriesInDom_findOneAdversaryAux hn rem
    have hdrop := weight_update_false_ge x i
    omega

private lemma weight_eval_findOneAdversaryAux {n : ℕ} (f : BitString n → Fin n) :
    ∀ (rem : ℕ) (x : BitString n),
      BitString.weight x ≤ BitString.weight ((findOneAdversaryAux n rem x).eval f) + rem
  | 0, x => by simp [findOneAdversaryAux, DTree.eval_leaf]
  | rem + 1, x => by
    simp only [findOneAdversaryAux, DTree.eval_node]
    have h1 := weight_update_false_ge x (f x)
    have h2 := weight_eval_findOneAdversaryAux f rem (Function.update x (f x) false)
    omega

lemma cost_findOneAdversaryAux (n rem : ℕ) (x : BitString n) (f : BitString n → Fin n) :
    (findOneAdversaryAux n rem x).cost f = rem := by
  induction rem generalizing x with
  | zero => simp [findOneAdversaryAux, DTree.cost_leaf]
  | succ rem ih =>
    simp only [findOneAdversaryAux, DTree.cost_node, ih]
    omega

lemma adversaryQueriesInDom_findOneSamplerAdversary {n k : ℕ} (hn : 0 < n) (hk : 2 * k ≤ n) :
    AdversaryQueriesInDom (findOneRel n) (findOneSamplerAdversary n k) := by
  apply adversaryQueriesInDom_findOneAdversaryAux hn k (fun _ => true)
  have hall : BitString.weight (fun _ : Fin n => true) = n := by
    simp [BitString.weight]
  omega

lemma cost_findOneSamplerAdversary (n k : ℕ) (f : BitString n → Fin n) :
    (findOneSamplerAdversary n k).cost f = k :=
  cost_findOneAdversaryAux n k (fun _ => true) f

private lemma findOneAdversaryAux_kills_prefix {n k : ℕ} [NeZero n] (v : Fin k → Fin n) :
    ∀ (rem : ℕ) (t : ℕ) (x : BitString n),
      t + rem ≤ k →
      (∀ j : Fin k, j.1 < t → x (v j) = false) →
      ∀ j : Fin k, j.1 < t + rem →
        (findOneAdversaryAux n rem x).eval (findOneTupleTree v).eval (v j) = false
  | 0, _, x, _, hpre, j, hj => by
    simpa [findOneAdversaryAux, DTree.eval_leaf] using hpre j hj
  | rem + 1, t, x, hle, hpre, j, hj => by
    simp only [findOneAdversaryAux, DTree.eval_node]
    have ht : t < k := by omega
    have hstep : ∀ j' : Fin k, j'.1 < t + 1 →
        Function.update x ((findOneTupleTree v).eval x) false (v j') = false := by
      intro j' hj'
      by_cases hlt : j'.1 < t
      · by_cases heq : v j' = (findOneTupleTree v).eval x
        · simp [heq]
        · rw [Function.update_of_ne heq]
          exact hpre j' hlt
      · have hjt : j' = ⟨t, ht⟩ := by
          apply Fin.ext
          change j'.1 = t
          omega
        rw [hjt]
        cases hxv : x (v ⟨t, ht⟩)
        · by_cases heq : v ⟨t, ht⟩ = (findOneTupleTree v).eval x
          · simp [heq]
          · rw [Function.update_of_ne heq]
            exact hxv
        · have hsplit : List.ofFn v =
              (List.ofFn fun u : Fin t => v ⟨u.1, by omega⟩) ++
                v ⟨t, ht⟩ :: (List.ofFn fun u : Fin (k - t - 1) => v ⟨t + 1 + u.1, by omega⟩) := by
            apply List.ext_getElem
            · simp; omega
            · intro m hm1 hm2
              simp only [List.getElem_ofFn]
              by_cases hm : m < t
              · rw [List.getElem_append_left (by simp [hm])]
                simp
              · rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_ofFn, List.getElem_cons]
                split_ifs with hmt
                · congr 1
                  apply Fin.ext
                  change m = t
                  omega
                · simp only [List.getElem_ofFn]
                  congr 1
                  apply Fin.ext
                  change m = t + 1 + (m - t - 1)
                  omega
          have heval : (findOneTupleTree v).eval x = v ⟨t, ht⟩ := by
            unfold findOneTupleTree
            rw [hsplit]
            apply eval_findOneListTree_first_true
            · intro a ha
              rw [List.mem_ofFn] at ha
              obtain ⟨u, rfl⟩ := ha
              exact hpre ⟨u.1, by omega⟩ u.2
            · exact hxv
          rw [heval, Function.update_self]
    have hrec := findOneAdversaryAux_kills_prefix v rem (t + 1)
      (Function.update x ((findOneTupleTree v).eval x) false) (by omega) hstep j (by omega)
    exact hrec

/-- Against `findOneRandSampler n k`, the `k`-query adversary succeeds with probability `1`
whenever `1 ≤ k` and `2 * k ≤ n`. -/
theorem advSuccessProb_findOneSamplerAdversary {n k : ℕ} [NeZero n]
    (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    advSuccessProb (findOneRel n) (findOneRandSampler n k) (findOneSamplerAdversary n k) = 1 := by
  have hn : 0 < n := NeZero.pos n
  rw [advSuccessProb_eq]
  dsimp only [findOneRandSampler]
  rw [PMF.toOuterMeasure_map_apply]
  have huniv :
      (findOneTupleTree (n := n) (k := k)) ⁻¹' { T : DTree (Fin n) Bool (Fin n) |
        IsAdversarialInput (findOneRel n) T ((findOneSamplerAdversary n k).eval T.eval) } =
        Set.univ := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    set x_out := (findOneSamplerAdversary n k).eval (findOneTupleTree v).eval
    have hall_wt : BitString.weight (fun _ : Fin n => true) = n := by
      simp [BitString.weight]
    have hwt_out : n ≤ 2 * BitString.weight x_out := by
      have hdrop := weight_eval_findOneAdversaryAux (findOneTupleTree v).eval k (fun _ => true)
      have hx_eq : x_out = (findOneAdversaryAux n k (fun _ => true)).eval
          (findOneTupleTree v).eval := rfl
      rw [← hx_eq] at hdrop
      omega
    have hdom_out : x_out ∈ (findOneRel n).dom := (mem_dom_findOneRel_iff hn).mpr hwt_out
    have hfalse_all : ∀ j : Fin k, x_out (v j) = false := by
      intro j
      exact findOneAdversaryAux_kills_prefix v k 0 (fun _ => true) (by omega)
        (fun _ h => by omega) j (by omega)
    have hk0 : 0 < k := by omega
    have heval_out : (findOneTupleTree v).eval x_out = v ⟨0, hk0⟩ := by
      unfold findOneTupleTree
      rw [eval_findOneListTree_all_false]
      · simp [hk0]
      · intro i hi
        rw [List.mem_ofFn] at hi
        obtain ⟨j, rfl⟩ := hi
        exact hfalse_all j
    rw [isAdversarialInput_iff]
    refine ⟨hdom_out, ?_⟩
    simp only [findOneRel_iff, heval_out, hfalse_all ⟨0, hk0⟩, Bool.false_eq_true, and_false,
      not_false_eq_true]
  rw [huniv]
  have huniv1 : (uniformPMF (Fin k → Fin n)).toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply, Set.indicator_univ]
    exact PMF.tsum_coe _
  rw [huniv1, ENNReal.toReal_one]

/-- Lemma 2: for every `1 ≤ k` and `n ≥ 2 * k`, `findOneRandSampler n k` uses at most `k` queries
and solves `FIND1_n` with error `(1 / 2) ^ k`, yet is not `(k + 1, 1 / 2)`-faux-deterministic. -/
theorem lemma_2_rand_not_fauxDet {n k : ℕ} [NeZero n] (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (findOneRandSampler n k).maxDepth ≤ k ∧
    IsRandSolver (findOneRel n) ((1 / 2 : ℝ) ^ k) (findOneRandSampler n k) ∧
    ¬ IsFauxDet (findOneRel n) (k + 1 : ℝ) (1 / 2) (findOneRandSampler n k) := by
  refine ⟨maxDepth_findOneRandSampler_le n k, isRandSolver_findOneRandSampler n k, ?_⟩
  intro hfaux
  rw [isFauxDet_iff] at hfaux
  have hn : 0 < n := NeZero.pos n
  have hdom := adversaryQueriesInDom_findOneSamplerAdversary hn hkn
  have hcost : ∀ f : BitString n → Fin n, ((findOneSamplerAdversary n k).cost f : ℝ) < k + 1 := by
    intro f
    rw [cost_findOneSamplerAdversary]
    linarith
  have hle := hfaux (findOneSamplerAdversary n k) hdom hcost
  rw [advSuccessProb_findOneSamplerAdversary hk1 hkn] at hle
  norm_num at hle

/-! ### Lemma 3: A non-verifiable problem in `FBPP \ FauxP` -/

/-- The `j`-th bit index inside the `ℓ`-th block of size `n / c`. -/
def blockCoord (n c : ℕ) (ℓ : Fin c) (j : Fin (n / c)) : Fin n :=
  ⟨ℓ.1 * (n / c) + j.1, by
    have h1 : (ℓ.1 + 1) * (n / c) ≤ c * (n / c) := Nat.mul_le_mul_right _ ℓ.2
    have h2 : c * (n / c) ≤ n := Nat.mul_div_le n c
    linarith [j.2]⟩

private lemma blockCoord_inj {n c : ℕ} {ℓ₁ ℓ₂ : Fin c} {j₁ j₂ : Fin (n / c)}
    (h : blockCoord n c ℓ₁ j₁ = blockCoord n c ℓ₂ j₂) :
    ℓ₁ = ℓ₂ ∧ j₁ = j₂ := by
  have hv : ℓ₁.1 * (n / c) + j₁.1 = ℓ₂.1 * (n / c) + j₂.1 := congrArg Fin.val h
  have hb : 0 < n / c := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.2
  have hdiv : ((n / c) * ℓ₁.1 + j₁.1) / (n / c) = ((n / c) * ℓ₂.1 + j₂.1) / (n / c) := by
    rw [mul_comm (n / c) ℓ₁.1, mul_comm (n / c) ℓ₂.1]
    exact congrArg (· / (n / c)) hv
  rw [Nat.mul_add_div hb, Nat.mul_add_div hb, Nat.div_eq_of_lt j₁.2, Nat.div_eq_of_lt j₂.2,
    add_zero, add_zero] at hdiv
  have hmod : ((n / c) * ℓ₁.1 + j₁.1) % (n / c) = ((n / c) * ℓ₂.1 + j₂.1) % (n / c) := by
    rw [mul_comm (n / c) ℓ₁.1, mul_comm (n / c) ℓ₂.1]
    exact congrArg (· % (n / c)) hv
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hmod
  exact ⟨Fin.ext hdiv, Fin.ext hmod⟩

/-- Parity of the `ℓ`-th block of `x` (of length `n / c`). -/
def blockParity (n c : ℕ) (x : BitString n) (ℓ : Fin c) : Bool :=
  decide ((∑ j : Fin (n / c), if x (blockCoord n c ℓ j) then (1 : ZMod 2) else 0) = 1)

/-- The `c`-block not-all-wrong parity search problem (Lemma 3): `z ∈ {0,1}^c` is valid for `x`
if `z ℓ` equals the parity of the `ℓ`-th block of `x` for at least one block `ℓ`. -/
def notAllWrongParityRel (n c : ℕ) : SearchRel n (BitString c) :=
  fun x z => ∃ ℓ : Fin c, z ℓ = blockParity n c x ℓ

lemma notAllWrongParityRel_iff {n c : ℕ} {x : BitString n} {z : BitString c} :
    notAllWrongParityRel n c x z ↔ ∃ ℓ : Fin c, z ℓ = blockParity n c x ℓ :=
  Iff.rfl

lemma dom_notAllWrongParityRel {n c : ℕ} (hc : 0 < c) :
    (notAllWrongParityRel n c).dom = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, mem_dom_iff, notAllWrongParityRel_iff]
  exact ⟨blockParity n c x, ⟨0, hc⟩, rfl⟩

/-- The `0`-query randomized algorithm guessing `z ∈ {0,1}^c` uniformly at random. -/
noncomputable def notAllWrongParityRandSolver (n c : ℕ) :
    RandDTree (Fin n) Bool (BitString c) where
  dist := (uniformPMF (BitString c)).map DTree.leaf
  bddDepth := ⟨0, by
    rintro d ⟨T, hT, rfl⟩
    rw [PMF.support_map] at hT
    obtain ⟨z, _, rfl⟩ := hT
    simp [DTree.depth_leaf]⟩

/-- Lemma 3 (randomized upper bound): guessing `z` uniformly at random uses `0` queries and
solves `notAllWrongParityRel n c` with error at most `(1 / 2) ^ c`. -/
theorem lemma_3_zero_query_rand (n c : ℕ) :
    (notAllWrongParityRandSolver n c).maxDepth = 0 ∧
    IsRandSolver (notAllWrongParityRel n c) ((1 / 2 : ℝ) ^ c)
      (notAllWrongParityRandSolver n c) := by
  constructor
  · apply Nat.eq_zero_of_le_zero
    rw [RandDTree.maxDepth_le_iff]
    intro T hT
    simp only [notAllWrongParityRandSolver, PMF.support_map, Set.mem_image] at hT
    obtain ⟨z, _, rfl⟩ := hT
    simp [DTree.depth_leaf]
  · rw [isRandSolver_iff]
    intro x _
    rw [RandDTree.errorProb_def]
    dsimp only [notAllWrongParityRandSolver]
    rw [PMF.toOuterMeasure_map_apply]
    let z_bad : BitString c := fun ℓ => !(blockParity n c x ℓ)
    have hpre : DTree.leaf ⁻¹' { T : DTree (Fin n) Bool (BitString c) |
        ¬ notAllWrongParityRel n c x (T.eval x) } = {z_bad} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, DTree.eval_leaf, notAllWrongParityRel_iff,
        not_exists, Set.mem_singleton_iff]
      constructor
      · intro h
        funext ℓ
        have hℓ := h ℓ
        cases hz : z ℓ <;> cases hp : blockParity n c x ℓ <;> simp_all [z_bad]
      · rintro rfl ℓ
        cases hp : blockParity n c x ℓ <;> simp [z_bad, hp]
    rw [hpre, PMF.toOuterMeasure_apply_singleton, uniformPMF_apply]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    push_cast
    rw [one_div, inv_pow]

/-- Adversarial input formed from `0^n` by flipping the `i`-th bit of each block `ℓ` where
`z ℓ = false`. -/
def parityAdvInput (n c : ℕ) (z : BitString c) (i : Fin (n / c)) : BitString n :=
  fun idx => decide (∃ ℓ : Fin c, idx = blockCoord n c ℓ i ∧ z ℓ = false)

private lemma blockParity_parityAdvInput_ne (n c : ℕ) (z : BitString c) (i : Fin (n / c))
    (ℓ : Fin c) :
    blockParity n c (parityAdvInput n c z i) ℓ ≠ z ℓ := by
  have hval : ∀ j : Fin (n / c),
      parityAdvInput n c z i (blockCoord n c ℓ j) = (decide (j = i) && !z ℓ) := by
    intro j
    unfold parityAdvInput
    by_cases hji : j = i
    · subst hji
      cases hz : z ℓ
      · simp only [Bool.not_false, Bool.and_true, decide_true, decide_eq_true_eq]
        exact ⟨ℓ, rfl, hz⟩
      · simp only [Bool.not_true, Bool.and_false, decide_eq_false_iff_not, not_exists, not_and]
        intro ℓ' heq
        have hℓ : ℓ = ℓ' := (blockCoord_inj heq).1
        subst hℓ
        simp [hz]
    · simp only [decide_eq_false hji, Bool.false_and, decide_eq_false_iff_not, not_exists, not_and]
      intro ℓ' heq
      exact absurd (blockCoord_inj heq).2 hji
  unfold blockParity
  have hsum :
      (∑ j : Fin (n / c),
          if parityAdvInput n c z i (blockCoord n c ℓ j) then (1 : ZMod 2) else 0) =
        if z ℓ = false then (1 : ZMod 2) else 0 := by
    rw [Finset.sum_eq_single i]
    · rw [hval i]
      cases hz : z ℓ <;> simp
    · intro j _ hji
      rw [hval j]
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  cases hz : z ℓ <;> decide

/-- Deterministic `1`-query adversary for `notAllWrongParityRel n c` parameterized by
`i : Fin (n / c)`: queries `0^n` to obtain `z` and outputs `parityAdvInput n c z i`. -/
def parityRefuteAdversary (n c : ℕ) (i : Fin (n / c)) :
    DTree (BitString n) (BitString c) (BitString n) :=
  DTree.node (fun _ => false) (fun z => DTree.leaf (parityAdvInput n c z i))

private lemma advSuccessProb_parityRefuteAdversary_sum_ge {n c k : ℕ}
    (hc : 0 < c) (hb : 0 < n / c) (𝒯 : RandDTree (Fin n) Bool (BitString c))
    (hdepth : 𝒯.maxDepth ≤ k) :
    ((n / c : ℕ) : ℝ) - (k : ℝ) ≤
      ∑ i : Fin (n / c), advSuccessProb (notAllWrongParityRel n c) 𝒯
        (parityRefuteAdversary n c i) := by
  classical
  have hrew : ∀ i : Fin (n / c),
      advSuccessProb (notAllWrongParityRel n c) 𝒯 (parityRefuteAdversary n c i) =
        ∑' T : DTree (Fin n) Bool (BitString c),
          if IsAdversarialInput (notAllWrongParityRel n c) T
              ((parityRefuteAdversary n c i).eval T.eval)
          then (𝒯.dist T).toReal else 0 := by
    intro i
    rw [advSuccessProb_eq]
    simpa using pmf_toOuterMeasure_toReal_eq_tsum 𝒯.dist
      { T | IsAdversarialInput (notAllWrongParityRel n c) T
        ((parityRefuteAdversary n c i).eval T.eval) }
  simp_rw [hrew]
  have hsumm : ∀ i : Fin (n / c), Summable (fun T : DTree (Fin n) Bool (BitString c) =>
      if IsAdversarialInput (notAllWrongParityRel n c) T
          ((parityRefuteAdversary n c i).eval T.eval)
      then (𝒯.dist T).toReal else 0) := by
    intro i
    refine (summable_pmf_toReal 𝒯.dist).of_nonneg_of_le (fun T => by split_ifs <;> positivity) ?_
    intro T
    split_ifs
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  rw [← Summable.tsum_finsetSum (fun i _ => hsumm i)]
  have hpoint : ∀ T : DTree (Fin n) Bool (BitString c),
      (𝒯.dist T).toReal * (((n / c : ℕ) : ℝ) - (k : ℝ)) ≤
        ∑ i : Fin (n / c),
          if IsAdversarialInput (notAllWrongParityRel n c) T
              ((parityRefuteAdversary n c i).eval T.eval)
          then (𝒯.dist T).toReal else 0 := by
    intro T
    by_cases hsupp : T ∈ 𝒯.dist.support
    · have hTd : T.depth ≤ k := (RandDTree.maxDepth_le_iff 𝒯).mp hdepth T hsupp
      let Q : Finset (Fin n) := T.queriedSet (fun _ => false)
      have hQcard : Q.card ≤ k := (DTree.card_queriedSet_le_depth T _).trans hTd
      let bad : Finset (Fin (n / c)) :=
        Q.image fun idx => ⟨idx.1 % (n / c), Nat.mod_lt _ hb⟩
      have hbad_card : bad.card ≤ k := Finset.card_image_le.trans hQcard
      have hgood : ∀ i : Fin (n / c), i ∉ bad →
          IsAdversarialInput (notAllWrongParityRel n c) T
            ((parityRefuteAdversary n c i).eval T.eval) := by
        intro i hi
        simp only [parityRefuteAdversary, DTree.eval_node, DTree.eval_leaf]
        set z := T.eval (fun _ => false)
        have hagree : ∀ idx ∈ Q, parityAdvInput n c z i idx = (fun _ => false) idx := by
          intro idx hidx
          unfold parityAdvInput
          simp only [decide_eq_false_iff_not, not_exists, not_and]
          intro ℓ hEq _
          apply hi
          refine Finset.mem_image.mpr ⟨idx, hidx, ?_⟩
          apply Fin.ext
          have hval : idx.1 = (n / c) * ℓ.1 + i.1 := by
            have := congrArg Fin.val hEq
            simpa [blockCoord, mul_comm] using this
          change idx.1 % (n / c) = i.1
          rw [hval, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
        have heval_eq : T.eval (parityAdvInput n c z i) = z :=
          DTree.eval_eq_of_eqOn_queriedSet T hagree
        rw [isAdversarialInput_iff]
        refine ⟨by rw [dom_notAllWrongParityRel hc]; trivial, ?_⟩
        rw [heval_eq, notAllWrongParityRel_iff]
        rintro ⟨ℓ, hℓ⟩
        exact blockParity_parityAdvInput_ne n c z i ℓ hℓ.symm
      have hsum_ge :
          (Finset.univ \ bad).card • (𝒯.dist T).toReal ≤
            ∑ i : Fin (n / c),
              if IsAdversarialInput (notAllWrongParityRel n c) T
                  ((parityRefuteAdversary n c i).eval T.eval)
              then (𝒯.dist T).toReal else 0 := by
        calc
          (Finset.univ \ bad).card • (𝒯.dist T).toReal
              = ∑ _i ∈ Finset.univ \ bad, (𝒯.dist T).toReal := by simp
          _ ≤ ∑ i ∈ Finset.univ \ bad,
                if IsAdversarialInput (notAllWrongParityRel n c) T
                    ((parityRefuteAdversary n c i).eval T.eval)
                then (𝒯.dist T).toReal else 0 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hg := hgood i (Finset.mem_sdiff.mp hi).2
              simp [hg]
          _ ≤ ∑ i : Fin (n / c),
                if IsAdversarialInput (notAllWrongParityRel n c) T
                    ((parityRefuteAdversary n c i).eval T.eval)
                then (𝒯.dist T).toReal else 0 := by
              exact Finset.sum_le_univ_sum_of_nonneg fun i => by split_ifs <;> positivity
      have hcard_sdiff : ((n / c : ℕ) : ℝ) - (k : ℝ) ≤ ((Finset.univ \ bad).card : ℝ) := by
        have hsub : bad ⊆ Finset.univ := Finset.subset_univ _
        have hcard : (Finset.univ \ bad).card + bad.card = n / c := by
          have := Finset.card_sdiff_add_card_eq_card hsub
          simpa using this
        have hbad_real : (bad.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hbad_card
        have hcard_real : ((Finset.univ \ bad).card : ℝ) + (bad.card : ℝ) = ((n / c : ℕ) : ℝ) := by
          exact_mod_cast hcard
        linarith
      calc
        (𝒯.dist T).toReal * (((n / c : ℕ) : ℝ) - (k : ℝ))
            ≤ (𝒯.dist T).toReal * ((Finset.univ \ bad).card : ℝ) :=
              mul_le_mul_of_nonneg_left hcard_sdiff ENNReal.toReal_nonneg
        _ = (Finset.univ \ bad).card • (𝒯.dist T).toReal := by
              rw [nsmul_eq_mul, mul_comm]
        _ ≤ _ := hsum_ge
    · have hzero : 𝒯.dist T = 0 := by
        simpa [PMF.mem_support_iff] using hsupp
      simp [hzero]
  have hlhs_summ : Summable (fun T : DTree (Fin n) Bool (BitString c) =>
      (𝒯.dist T).toReal * (((n / c : ℕ) : ℝ) - (k : ℝ))) :=
    (summable_pmf_toReal 𝒯.dist).mul_right _
  have hrhs_summ : Summable (fun T : DTree (Fin n) Bool (BitString c) =>
      ∑ i : Fin (n / c),
        if IsAdversarialInput (notAllWrongParityRel n c) T
            ((parityRefuteAdversary n c i).eval T.eval)
        then (𝒯.dist T).toReal else 0) :=
    summable_sum fun i _ => hsumm i
  have htsum_le := Summable.tsum_le_tsum hpoint hlhs_summ hrhs_summ
  rw [tsum_mul_right, tsum_pmf_toReal, one_mul] at htsum_le
  exact htsum_le

/-- Lemma 3 (1-query refutation): every randomized distribution `𝒯` of depth `≤ k` for
`notAllWrongParityRel n c` is refuted by a deterministic `1`-query adversary with probability at
least `1 - k / ⌊n / c⌋`. -/
theorem lemma_3_one_query_refutation {n c k : ℕ} (hc : 0 < c) (hb : 0 < n / c)
    (𝒯 : RandDTree (Fin n) Bool (BitString c)) (hdepth : 𝒯.maxDepth ≤ k) :
    ∃ A : DTree (BitString n) (BitString c) (BitString n),
      AdversaryQueriesInDom (notAllWrongParityRel n c) A ∧
      (∀ f : BitString n → BitString c, A.cost f ≤ 1) ∧
      1 - (k : ℝ) / ((n / c : ℕ) : ℝ) ≤ advSuccessProb (notAllWrongParityRel n c) 𝒯 A := by
  have hsum := advSuccessProb_parityRefuteAdversary_sum_ge hc hb 𝒯 hdepth
  have hne : (Finset.univ : Finset (Fin (n / c))).Nonempty := ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin (n / c))),
      1 - (k : ℝ) / ((n / c : ℕ) : ℝ) ≤
        advSuccessProb (notAllWrongParityRel n c) 𝒯 (parityRefuteAdversary n c i) := by
    by_contra hlt
    push Not at hlt
    have hstrict :
        ∑ i : Fin (n / c), advSuccessProb (notAllWrongParityRel n c) 𝒯
            (parityRefuteAdversary n c i) <
          ∑ _i : Fin (n / c), (1 - (k : ℝ) / ((n / c : ℕ) : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne fun i hi => hlt i hi
    have hb_ne : ((n / c : ℕ) : ℝ) ≠ 0 := by positivity
    have hrhs : ∑ _i : Fin (n / c), (1 - (k : ℝ) / ((n / c : ℕ) : ℝ)) =
        ((n / c : ℕ) : ℝ) - (k : ℝ) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      field_simp [hb_ne]
    linarith
  obtain ⟨i, _, hi⟩ := hex
  refine ⟨parityRefuteAdversary n c i, ?_, ?_, hi⟩
  · refine .node (fun _ => false) (by rw [dom_notAllWrongParityRel hc]; trivial) _ fun z => .leaf _
  · intro f
    simp [parityRefuteAdversary, DTree.cost_node, DTree.cost_leaf]

/-- Exact `1 - c * k / n` form of Lemma 3 when `c ∣ n`. -/
theorem lemma_3_one_query_refutation_of_dvd {n c k : ℕ} (hc : 0 < c) (hn : 0 < n) (hdvd : c ∣ n)
    (𝒯 : RandDTree (Fin n) Bool (BitString c)) (hdepth : 𝒯.maxDepth ≤ k) :
    ∃ A : DTree (BitString n) (BitString c) (BitString n),
      AdversaryQueriesInDom (notAllWrongParityRel n c) A ∧
      (∀ f : BitString n → BitString c, A.cost f ≤ 1) ∧
      1 - (c * k : ℝ) / (n : ℝ) ≤ advSuccessProb (notAllWrongParityRel n c) 𝒯 A := by
  have hmul : c * (n / c) = n := Nat.mul_div_cancel' hdvd
  have hb : 0 < n / c := by
    rcases Nat.eq_zero_or_pos (n / c) with h0 | hpos
    · rw [h0, mul_zero] at hmul
      omega
    · exact hpos
  obtain ⟨A, hdom, hcost, hprob⟩ := lemma_3_one_query_refutation hc hb 𝒯 hdepth
  refine ⟨A, hdom, hcost, ?_⟩
  have hmul_real : (c : ℝ) * ((n / c : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
  have hc_ne : (c : ℝ) ≠ 0 := by positivity
  have : (n : ℝ) ≠ 0 := by positivity
  have hb_ne : ((n / c : ℕ) : ℝ) ≠ 0 := by positivity
  have heq : (k : ℝ) / ((n / c : ℕ) : ℝ) = (c * k : ℝ) / (n : ℝ) := by
    rw [← hmul_real]
    field_simp [hc_ne, hb_ne]
  simpa [heq] using hprob

/-- Number of blocks `c(n) = 2 + ⌊(log n)²⌋` for the asymptotic `FBPP \ FauxP` witness. -/
noncomputable def notAllWrongParityBlocks (n : ℕ) : ℕ :=
  2 + Nat.floor ((Real.log (n : ℝ)) ^ 2)

/-- Asymptotic search problem family witnessing `FBPP ⊄ FauxP` (Lemma 3). -/
noncomputable def notAllWrongParityFamily :
    SearchFamily (fun n => BitString (notAllWrongParityBlocks n)) :=
  fun n => notAllWrongParityRel n (notAllWrongParityBlocks n)

private lemma not_hasVerifierDepth_notAllWrongParityRel {n c v : ℕ}
    (hc : 0 < c) (hv : v < c * (n / c)) :
    ¬ HasVerifierDepth (notAllWrongParityRel n c) v := by
  intro hV
  let z : BitString c := fun _ => true
  obtain ⟨V, hVdepth, hVeval⟩ := hasVerifierDepth_iff.mp hV z
  let x₀ : BitString n := fun _ => false
  have hx₀_dom : x₀ ∈ (notAllWrongParityRel n c).dom := by
    rw [dom_notAllWrongParityRel hc]; trivial
  have hx₀_not : ¬ notAllWrongParityRel n c x₀ z := by
    rw [notAllWrongParityRel_iff]
    rintro ⟨ℓ, hℓ⟩
    have hpar : blockParity n c x₀ ℓ = false := by
      unfold blockParity x₀
      simp
    have htrue : z ℓ = true := rfl
    rw [htrue, hpar] at hℓ
    cases hℓ
  have hVx₀ : V.eval x₀ = false := by
    by_contra hne
    have ht : V.eval x₀ = true := by cases h : V.eval x₀ <;> simp_all
    exact hx₀_not ((hVeval x₀ hx₀_dom).mp ht)
  let Q : Finset (Fin n) := V.queriedSet x₀
  have hQ_card : Q.card ≤ v := (DTree.card_queriedSet_le_depth V x₀).trans hVdepth
  let allCoords : Finset (Fin n) :=
    (Finset.univ : Finset (Fin c × Fin (n / c))).image (fun p => blockCoord n c p.1 p.2)
  have hall_card : allCoords.card = c * (n / c) := by
    rw [Finset.card_image_of_injective _ (fun p₁ p₂ hp => by
      have h := blockCoord_inj hp
      exact Prod.ext h.1 h.2)]
    simp [Fintype.card_prod, Fintype.card_fin]
  have hex_diff : (allCoords \ Q).Nonempty := by
    rw [← Finset.card_pos]
    have h1 : allCoords.card ≤ (allCoords \ Q).card + Q.card := by
      have hsub : allCoords ⊆ (allCoords \ Q) ∪ Q := fun a ha => by
        by_cases hq : a ∈ Q
        · exact Finset.mem_union_right _ hq
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, hq⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨idx, hidx⟩ := hex_diff
  obtain ⟨hidx_all, hidx_notQ⟩ := Finset.mem_sdiff.mp hidx
  obtain ⟨⟨ℓ₀, j₀⟩, _, rfl⟩ := Finset.mem_image.mp hidx_all
  let x₁ : BitString n := fun idx => decide (idx = blockCoord n c ℓ₀ j₀)
  have hx₁_dom : x₁ ∈ (notAllWrongParityRel n c).dom := by
    rw [dom_notAllWrongParityRel hc]; trivial
  have hagree : ∀ idx ∈ Q, x₁ idx = x₀ idx := by
    intro idx hq
    have hne : idx ≠ blockCoord n c ℓ₀ j₀ := fun heq => hidx_notQ (heq ▸ hq)
    simp [x₁, x₀, hne]
  have hVx₁ : V.eval x₁ = false := by
    rw [DTree.eval_eq_of_eqOn_queriedSet V hagree, hVx₀]
  have hx₁_rel : notAllWrongParityRel n c x₁ z := by
    rw [notAllWrongParityRel_iff]
    refine ⟨ℓ₀, ?_⟩
    have hpar : blockParity n c x₁ ℓ₀ = true := by
      unfold blockParity
      have hsum :
          (∑ j : Fin (n / c),
            if x₁ (blockCoord n c ℓ₀ j) then (1 : ZMod 2) else 0) = 1 := by
        rw [Finset.sum_eq_single j₀]
        · simp [x₁]
        · intro j _ hj
          have hne : blockCoord n c ℓ₀ j ≠ blockCoord n c ℓ₀ j₀ :=
            fun heq => hj (blockCoord_inj heq).2
          simp [x₁, hne]
        · intro hmem
          exact absurd (Finset.mem_univ j₀) hmem
      rw [hsum]; decide
    have htrue : z ℓ₀ = true := rfl
    rw [htrue, hpar]
  have hVt : V.eval x₁ = true := (hVeval x₁ hx₁_dom).mpr hx₁_rel
  rw [hVx₁] at hVt
  cases hVt

/-- Lemma 3 (asymptotic): `notAllWrongParityFamily` lies in `FBPP`, does not lie in `FNP`
(non-verifiable), and does not lie in `FauxP`. -/
theorem lemma_3_asymptotic :
    InFBPP notAllWrongParityFamily ∧
    ¬ InFNP notAllWrongParityFamily ∧
    ¬ InFauxP notAllWrongParityFamily := by
  refine ⟨?_, ?_, ?_⟩
  · rw [inFBPP_iff]
    refine ⟨fun _ => 0, fun n => notAllWrongParityRandSolver n (notAllWrongParityBlocks n),
      isPolyLog_iff.mpr ⟨0, 0, le_rfl, Filter.Eventually.of_forall fun _ => by simp⟩, ?_⟩
    intro n
    obtain ⟨hdep, hsol⟩ := lemma_3_zero_query_rand n (notAllWrongParityBlocks n)
    refine ⟨le_of_eq hdep, ?_⟩
    rw [isRandSolver_iff] at hsol ⊢
    intro x hx
    have hge2 : 2 ≤ notAllWrongParityBlocks n := Nat.le_add_right 2 _
    have hpow : ((1 / 2 : ℝ) ^ notAllWrongParityBlocks n) ≤ (1 / 3 : ℝ) := by
      calc
        (1 / 2 : ℝ) ^ notAllWrongParityBlocks n ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hge2
        _ ≤ 1 / 3 := by norm_num
    exact (hsol x hx).trans hpow
  · rw [inFNP_iff]
    rintro ⟨v, hv_poly, hv_depth⟩
    rw [isPolyLog_iff] at hv_poly
    obtain ⟨C, k, hC, hv_ev⟩ := hv_poly
    have htend :
        Filter.Tendsto (fun x : ℝ => Real.log x ^ (k + 2) / (1 * x + 0))
          Filter.atTop (nhds 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 (k + 2) one_ne_zero
    have htend_nat :
        Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ (k + 2) / (n : ℝ))
          Filter.atTop (nhds 0) := by
      have hcomp := htend.comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using hcomp
    have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log (n : ℝ) ^ (k + 2) / (n : ℝ) < (4 * (C + 2))⁻¹ :=
      htend_nat.eventually (gt_mem_nhds (by positivity))
    have hlog_big : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hexp_le : Real.exp 1 ≤ (n : ℝ) := by
        have h1 : Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.exp 1) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (Real.exp 1) ≤ n)
        linarith
      exact (Real.le_log_iff_exp_le hn_pos).mpr hexp_le
    have hev : ∀ᶠ _ : ℕ in Filter.atTop, False := by
      filter_upwards [hv_ev, hsmall, hlog_big, Filter.eventually_ge_atTop 3]
        with n hvn hsm hlog_ge1 hn3
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
      have hc_le : (notAllWrongParityBlocks n : ℝ) ≤ 3 * Real.log (n : ℝ) ^ 2 := by
        unfold notAllWrongParityBlocks
        push_cast
        have hfl : (Nat.floor (Real.log (n : ℝ) ^ 2) : ℝ) ≤ Real.log (n : ℝ) ^ 2 :=
          Nat.floor_le (sq_nonneg _)
        have hsq : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
        linarith
      have hv_lt : (v n : ℝ) + notAllWrongParityBlocks n < (n : ℝ) / 2 := by
        have hv1 : ((v n + 1 : ℕ) : ℝ) ≤ (C + 1) * Real.log (n : ℝ) ^ k := by
          push_cast
          have hpk : (1 : ℝ) ≤ Real.log (n : ℝ) ^ k := one_le_pow₀ hlog_ge1
          linarith
        have hsum_le :
            2 * ((v n : ℝ) + notAllWrongParityBlocks n) ≤
              2 * (C + 4) * Real.log (n : ℝ) ^ (k + 2) := by
          have hpow1 : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
          have hpowk : (1 : ℝ) ≤ Real.log (n : ℝ) ^ k := one_le_pow₀ hlog_ge1
          have hvk : Real.log (n : ℝ) ^ k ≤ Real.log (n : ℝ) ^ (k + 2) := by
            rw [pow_add]
            exact le_mul_of_one_le_right (pow_nonneg hlog_nonneg k) hpow1
          have h2k : Real.log (n : ℝ) ^ 2 ≤ Real.log (n : ℝ) ^ (k + 2) := by
            rw [pow_add]
            exact le_mul_of_one_le_left (sq_nonneg _) hpowk
          nlinarith
        have hbound : 4 * (C + 2) * Real.log (n : ℝ) ^ (k + 2) < (n : ℝ) := by
          have hpos : (0 : ℝ) < 4 * (C + 2) := by positivity
          rw [div_lt_iff₀ hn_pos] at hsm
          have hmul := mul_lt_mul_of_pos_left hsm hpos
          rwa [mul_inv_cancel_left₀ (ne_of_gt hpos)] at hmul
        have hlogk2 : 0 ≤ Real.log (n : ℝ) ^ (k + 2) := pow_nonneg hlog_nonneg _
        nlinarith
      have hc_pos : 0 < notAllWrongParityBlocks n := by
        unfold notAllWrongParityBlocks; omega
      have hlt_nat : v n + notAllWrongParityBlocks n < n := by
        have : (v n : ℝ) + notAllWrongParityBlocks n < (n : ℝ) := by linarith
        exact_mod_cast this
      have hmul_gt : v n < notAllWrongParityBlocks n * (n / notAllWrongParityBlocks n) := by
        have hmod : n < notAllWrongParityBlocks n * (n / notAllWrongParityBlocks n) +
            notAllWrongParityBlocks n := by
          have := Nat.div_add_mod n (notAllWrongParityBlocks n)
          have := Nat.mod_lt n hc_pos
          omega
        omega
      exact not_hasVerifierDepth_notAllWrongParityRel hc_pos hmul_gt (hv_depth n)
    obtain ⟨_, hn⟩ := hev.exists
    exact hn
  · rw [inFauxP_iff]
    rintro ⟨d, 𝒯, hd, hdepth, hfaux⟩
    rw [isPolyLog_iff] at hd
    obtain ⟨C, k, hC, hd_ev⟩ := hd
    have hpoly2 : IsPoly (fun _ => (2 : ℝ)) :=
      isPoly_iff.mpr ⟨2, 0, by norm_num, Filter.Eventually.of_forall fun _ => by simp⟩
    obtain ⟨ε, hε_negl, hε_faux⟩ := hfaux (fun _ => (2 : ℝ)) hpoly2
    rw [isNegligible_iff] at hε_negl
    have htend :
        Filter.Tendsto (fun x : ℝ => Real.log x ^ (k + 2) / (1 * x + 0))
          Filter.atTop (nhds 0) :=
      Real.tendsto_pow_log_div_mul_add_atTop 1 0 (k + 2) one_ne_zero
    have htend_nat :
        Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ (k + 2) / (n : ℝ))
          Filter.atTop (nhds 0) := by
      have hcomp := htend.comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using hcomp
    have hsmall : ∀ᶠ n : ℕ in Filter.atTop,
        Real.log (n : ℝ) ^ (k + 2) / (n : ℝ) < (12 * (C + 2))⁻¹ :=
      htend_nat.eventually (gt_mem_nhds (by positivity))
    have hlog_big : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ Real.log (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 1) + 1)] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        exact_mod_cast (by omega : 0 < n)
      have hexp_le : Real.exp 1 ≤ (n : ℝ) := by
        have h1 : Real.exp 1 ≤ (Nat.ceil (Real.exp 1) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.exp 1) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil (Real.exp 1) ≤ n)
        linarith
      exact (Real.le_log_iff_exp_le hn_pos).mpr hexp_le
    have hev : ∀ᶠ _ : ℕ in Filter.atTop, False := by
      filter_upwards [hd_ev, hε_faux, hε_negl 1, hsmall, hlog_big, Filter.eventually_ge_atTop 3]
        with n hdn hfauxn hεn hsm hlog_ge1 hn3
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
      have hc_le : (notAllWrongParityBlocks n : ℝ) ≤ 3 * Real.log (n : ℝ) ^ 2 := by
        unfold notAllWrongParityBlocks
        push_cast
        have hfl : (Nat.floor (Real.log (n : ℝ) ^ 2) : ℝ) ≤ Real.log (n : ℝ) ^ 2 :=
          Nat.floor_le (sq_nonneg _)
        have hsq : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
        linarith
      have hd1_le : ((d n + 1 : ℕ) : ℝ) ≤ (C + 1) * Real.log (n : ℝ) ^ k := by
        push_cast
        have hpk : (1 : ℝ) ≤ Real.log (n : ℝ) ^ k := one_le_pow₀ hlog_ge1
        linarith
      have hprod_le :
          4 * (notAllWrongParityBlocks n : ℝ) * ((d n + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        have h1 : 4 * (notAllWrongParityBlocks n : ℝ) * ((d n + 1 : ℕ) : ℝ) ≤
            12 * (C + 1) * Real.log (n : ℝ) ^ (k + 2) := by
          have hpow : Real.log (n : ℝ) ^ 2 * Real.log (n : ℝ) ^ k =
              Real.log (n : ℝ) ^ (k + 2) := by rw [← pow_add, add_comm]
          have hmul := mul_le_mul hc_le hd1_le (by positivity) (by positivity)
          nlinarith [hpow]
        have h2 : 12 * (C + 2) * Real.log (n : ℝ) ^ (k + 2) < (n : ℝ) := by
          have hpos : (0 : ℝ) < 12 * (C + 2) := by positivity
          rw [div_lt_iff₀ hn_pos] at hsm
          have hmul := mul_lt_mul_of_pos_left hsm hpos
          rw [mul_inv_cancel_left₀ (ne_of_gt hpos)] at hmul
          linarith
        have hlogk2 : 0 ≤ Real.log (n : ℝ) ^ (k + 2) := pow_nonneg hlog_nonneg _
        nlinarith
      have hnat_le : 4 * notAllWrongParityBlocks n * (d n + 1) ≤ n := by
        exact_mod_cast hprod_le
      have hc_pos : 0 < notAllWrongParityBlocks n := by
        unfold notAllWrongParityBlocks; omega
      have hb_ge : 4 * (d n + 1) ≤ n / notAllWrongParityBlocks n :=
        (Nat.le_div_iff_mul_le hc_pos).mpr (by linarith)
      have hb_pos : 0 < n / notAllWrongParityBlocks n := by omega
      obtain ⟨A, hAdom, hAcost, hAprob⟩ :=
        lemma_3_one_query_refutation hc_pos hb_pos (𝒯 n) (hdepth n)
      have hAcost2 : ∀ f, (A.cost f : ℝ) < 2 := by
        intro f
        have := hAcost f
        exact_mod_cast (by omega : A.cost f < 2)
      rw [isFauxDet_iff] at hfauxn
      have hA_le : advSuccessProb (notAllWrongParityRel n (notAllWrongParityBlocks n)) (𝒯 n) A ≤
          ε n := hfauxn A hAdom hAcost2
      have hε_le : ε n ≤ 1 / 2 := by
        have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        calc
          ε n ≤ (n : ℝ) ^ (-(1 : ℤ)) := hεn
          _ = (n : ℝ)⁻¹ := by simp
          _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2n
          _ = 1 / 2 := by norm_num
      have hfrac : (d n : ℝ) / ((n / notAllWrongParityBlocks n : ℕ) : ℝ) ≤ 1 / 4 := by
        have hb_real : (4 * (d n + 1) : ℝ) ≤ ((n / notAllWrongParityBlocks n : ℕ) : ℝ) := by
          exact_mod_cast hb_ge
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        linarith
      linarith
    obtain ⟨_, hn⟩ := hev.exists
    exact hn

/-! ### Lemma 4: Pseudodeterministic algorithms with negligible error are faux-deterministic -/

/-- Lemma 4 (quantitative): if `𝒯` is a `δ`-pseudodeterministic solver for `R` (`0 ≤ δ`), then
`𝒯` is `(q, q * δ)`-faux-deterministic for every `q : ℕ`. -/
theorem isFauxDet_of_isPseudoDetSolver {n : ℕ} {O : Type*} {R : SearchRel n O} {δ : ℝ}
    {𝒯 : RandDTree (Fin n) Bool O} (hδ : 0 ≤ δ) (h : IsPseudoDetSolver R δ 𝒯) (q : ℕ) :
    IsFauxDet R (q : ℝ) ((q : ℝ) * δ) 𝒯 := by
  classical
  rw [isFauxDet_iff]
  rw [isPseudoDetSolver_iff] at h
  intro A hdom hcost
  by_cases hdom_ne : R.dom.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hdom_ne
    obtain ⟨y₀, _⟩ := mem_dom_iff.mp hx₀
    let f : BitString n → O := fun x =>
      if hx : x ∈ R.dom then Classical.choose (h x hx) else y₀
    have hf_valid : ∀ x ∈ R.dom, R x (f x) := by
      intro x hx
      simp only [f, hx, ↓reduceDIte]
      exact (Classical.choose_spec (h x hx)).1
    have hf_err : ∀ x ∈ R.dom,
        (𝒯.dist.toOuterMeasure { T : DTree (Fin n) Bool O | T.eval x ≠ f x }).toReal ≤ δ := by
      intro x hx
      simp only [f, hx, ↓reduceDIte]
      exact (Classical.choose_spec (h x hx)).2
    let xstar : BitString n := A.eval f
    let S_pts : Finset (BitString n) :=
      if xstar ∈ R.dom then insert xstar (A.queriedSet f) else A.queriedSet f
    have hS_dom : ∀ z ∈ S_pts, z ∈ R.dom := by
      intro z hz
      dsimp only [S_pts] at hz
      split_ifs at hz with hxstar
      · rw [Finset.mem_insert] at hz
        rcases hz with rfl | hz'
        · exact hxstar
        · exact mem_dom_of_mem_queriedSet hdom f hz'
      · exact mem_dom_of_mem_queriedSet hdom f hz
    have hS_card : S_pts.card ≤ q := by
      have hcost_lt : A.cost f < q := by exact_mod_cast hcost f
      have hqcard : (A.queriedSet f).card ≤ A.cost f := DTree.card_queriedSet_le_cost A f
      dsimp only [S_pts]
      split_ifs
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · omega
    have hsub :
        { T : DTree (Fin n) Bool O | IsAdversarialInput R T (A.eval T.eval) } ⊆
          ⋃ z ∈ S_pts, { T : DTree (Fin n) Bool O | T.eval z ≠ f z } := by
      intro T hT
      by_cases hagree : ∀ z ∈ A.queriedSet f, T.eval z = f z
      · have heval : A.eval T.eval = xstar :=
          DTree.eval_eq_of_eqOn_queriedSet A hagree
        rw [Set.mem_ofPred_eq, heval, isAdversarialInput_iff] at hT
        have hne : T.eval xstar ≠ f xstar := fun heq => hT.2 (heq.symm ▸ hf_valid xstar hT.1)
        refine Set.mem_biUnion ?_ hne
        simp [S_pts, hT.1]
      · push Not at hagree
        obtain ⟨z, hz, hzne⟩ := hagree
        refine Set.mem_biUnion ?_ hzne
        dsimp only [S_pts]
        split_ifs
        · exact Finset.mem_insert_of_mem hz
        · exact hz
    have hbiUnion :
        𝒯.dist.toOuterMeasure (⋃ z ∈ S_pts, { T : DTree (Fin n) Bool O | T.eval z ≠ f z }) ≤
          ∑ z ∈ S_pts, 𝒯.dist.toOuterMeasure { T : DTree (Fin n) Bool O | T.eval z ≠ f z } := by
      induction S_pts using Finset.induction with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (MeasureTheory.measure_union_le _ _).trans (add_le_add_right ih _)
    have hmeas_le :
        𝒯.dist.toOuterMeasure
            { T : DTree (Fin n) Bool O | IsAdversarialInput R T (A.eval T.eval) } ≤
          ∑ z ∈ S_pts, 𝒯.dist.toOuterMeasure { T : DTree (Fin n) Bool O | T.eval z ≠ f z } :=
      (𝒯.dist.toOuterMeasure.mono hsub).trans hbiUnion
    have hsum_ne_top :
        (∑ z ∈ S_pts, 𝒯.dist.toOuterMeasure { T : DTree (Fin n) Bool O | T.eval z ≠ f z }) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun z _ => pmf_toOuterMeasure_ne_top 𝒯.dist _
    rw [advSuccessProb_eq]
    calc (𝒯.dist.toOuterMeasure
          { T : DTree (Fin n) Bool O | IsAdversarialInput R T (A.eval T.eval) }).toReal
        ≤ (∑ z ∈ S_pts, 𝒯.dist.toOuterMeasure { T | T.eval z ≠ f z }).toReal :=
          ENNReal.toReal_mono hsum_ne_top hmeas_le
      _ = ∑ z ∈ S_pts, (𝒯.dist.toOuterMeasure { T | T.eval z ≠ f z }).toReal :=
          ENNReal.toReal_sum fun z _ => pmf_toOuterMeasure_ne_top 𝒯.dist _
      _ ≤ ∑ _z ∈ S_pts, δ := Finset.sum_le_sum fun z hz => hf_err z (hS_dom z hz)
      _ = (S_pts.card : ℝ) * δ := by simp
      _ ≤ (q : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hS_card) hδ
  · have hempty : { T : DTree (Fin n) Bool O | IsAdversarialInput R T (A.eval T.eval) } = ∅ := by
      ext T
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, isAdversarialInput_iff]
      exact fun hT => hdom_ne ⟨A.eval T.eval, hT.1⟩
    simp only [advSuccessProb_eq, hempty, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    positivity

/-- Lemma 4 (asymptotic): a `polylog(n)`-depth pseudodeterministic solver with negligible failure
probability witnesses membership in `FauxP`. -/
theorem inFauxP_of_negl_pseudoDet {O : ℕ → Type*} {S : SearchFamily O}
    (d : ℕ → ℕ) (𝒯 : ∀ n, RandDTree (Fin n) Bool (O n)) (δ : ℕ → ℝ)
    (hd : IsPolyLog d) (hdepth : ∀ n, (𝒯 n).maxDepth ≤ d n)
    (hδ_negl : IsNegligible δ)
    (hpseudo : ∀ᶠ n in Filter.atTop, IsPseudoDetSolver (S n) (δ n) (𝒯 n)) :
    InFauxP S := by
  rw [inFauxP_iff]; rw [isNegligible_iff] at hδ_negl
  refine ⟨d, 𝒯, hd, hdepth, fun p hp => ?_⟩
  obtain ⟨C, c, hC, hp_ev⟩ := isPoly_iff.mp hp
  let q : ℕ → ℕ := fun n => Nat.ceil (max 0 (p n))
  let δ' : ℕ → ℝ := fun n => max 0 (δ n)
  refine ⟨fun n => (q n : ℝ) * δ' n, ?_, ?_⟩
  · rw [isNegligible_iff]; intro k
    have hδ'_negl : ∀ᶠ n : ℕ in Filter.atTop, δ' n ≤ (n : ℝ) ^ (-((k + c + 1 : ℕ) : ℤ)) := by
      filter_upwards [hδ_negl (k + c + 1)] with n hn; exact max_le (by positivity) hn
    filter_upwards [hp_ev, hδ'_negl, Filter.eventually_ge_atTop (Nat.ceil (C + 1) + 1)]
      with n hpn hδn hn_big
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hC1_le_n : C + 1 ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (C + 1) ≤ n))
    have hq_le : (q n : ℝ) ≤ (n : ℝ) ^ (c + 1) := by
      have h1 := Nat.ceil_lt_add_one (le_max_left 0 (p n))
      have h2 : max 0 (p n) ≤ C * (n : ℝ) ^ c := max_le (by positivity) hpn
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ c := one_le_pow₀ hn_ge1
      nlinarith [show (n : ℝ) ^ (c + 1) = (n : ℝ) * (n : ℝ) ^ c by rw [pow_succ']]
    calc (q n : ℝ) * δ' n
        ≤ (n : ℝ) ^ (c + 1) * (n : ℝ) ^ (-((k + c + 1 : ℕ) : ℤ)) :=
          mul_le_mul hq_le hδn (le_max_left _ _) (by positivity)
      _ = (n : ℝ) ^ (-(k : ℤ)) := by
          rw [← zpow_natCast, ← zpow_add₀ hn_pos.ne']
          congr 1; push_cast; ring
  · filter_upwards [hpseudo] with n hpn
    have hp' : IsPseudoDetSolver (S n) (δ' n) (𝒯 n) := by
      rw [isPseudoDetSolver_iff] at hpn ⊢
      intro x hx
      obtain ⟨y, hy, herr⟩ := hpn x hx
      exact ⟨y, hy, herr.trans (le_max_right _ _)⟩
    have hfaux_q := isFauxDet_of_isPseudoDetSolver (le_max_left 0 (δ n)) hp' (q n)
    have hle : p n ≤ (q n : ℝ) := (le_max_right 0 (p n)).trans (Nat.le_ceil _)
    exact isFauxDet_mono hfaux_q hle le_rfl

/-- Lemma 4 (`PseudoP ⊆ FauxP`): every `polylog(n)`-depth `(1 / 3)`-error pseudodeterministic
algorithm amplifies via majority vote over `2 * ((Nat.log 2 n) ^ 2 + 1)` repetitions to a
`polylog(n)`-depth faux-deterministic algorithm. -/
theorem inFauxP_of_inPseudoP {O : ℕ → Type*} {S : SearchFamily O} (h : InPseudoP S) :
    InFauxP S := by
  rw [inPseudoP_iff] at h
  obtain ⟨d, 𝒯, hd, h𝒯⟩ := h
  let k : ℕ → ℕ := fun n => (Nat.log 2 n) ^ 2 + 1
  refine inFauxP_of_negl_pseudoDet (fun n => 2 * k n * d n)
    (fun n => majorityRandDTree (𝒯 n) (2 * k n))
    (fun n => (8 / 9 : ℝ) ^ k n)
    (isPolyLog_amplifiedDepth hd)
    (fun n => (maxDepth_majorityRandDTree_le (𝒯 n) (2 * k n)).trans
      (Nat.mul_le_mul_left _ (h𝒯 n).1))
    isNegligible_eight_ninths_logSq_add_one
    (Filter.Eventually.of_forall fun n => isPseudoDetSolver_majority (h𝒯 n).2 (k n))

/-! ### Non-vacuity witnesses -/

/-- Non-constant search family asking for the first input bit `x 0` (or `false` when `n = 0`). -/
def firstBitSearchFamily : SearchFamily (fun _ => Bool) :=
  fun n x b => if h : 0 < n then b = x ⟨0, h⟩ else b = false

private def firstBitTree : ∀ n : ℕ, DTree (Fin n) Bool Bool
  | 0 => DTree.leaf false
  | _ + 1 => DTree.dictator ⟨0, Nat.zero_lt_succ _⟩

private lemma eval_firstBitTree (n : ℕ) (x : BitString n) :
    firstBitSearchFamily n x ((firstBitTree n).eval x) := by
  cases n with
  | zero => simp [firstBitSearchFamily, firstBitTree, DTree.eval_leaf]
  | succ m => simp [firstBitSearchFamily, firstBitTree, DTree.eval_dictator]

private lemma depth_firstBitTree_le (n : ℕ) : (firstBitTree n).depth ≤ 1 := by
  cases n with
  | zero => simp [firstBitTree, DTree.depth_leaf]
  | succ m => simp [firstBitTree, DTree.dictator_def, DTree.depth_node, DTree.depth_leaf]

/-- Unconditional non-degenerate witness for `IsFauxDet` on `n = 2` (the non-constant first-bit
search problem is `(q, 0)`-faux-deterministic for every `q`). -/
theorem exists_nontrivial_isFauxDet :
    ∃ (R : SearchRel 2 Bool) (𝒯 : RandDTree (Fin 2) Bool Bool),
      (∃ x₁ x₂ : BitString 2, ∀ y : Bool, ¬ (R x₁ y ∧ R x₂ y)) ∧
      𝒯.maxDepth = 1 ∧ ∀ q : ℝ, IsFauxDet R q 0 𝒯 := by
  refine ⟨firstBitSearchFamily 2, RandDTree.ofDTree (firstBitTree 2), ?_, ?_, ?_⟩
  · refine ⟨fun _ => false, fun _ => true, fun y hy => ?_⟩
    simp [firstBitSearchFamily] at hy
  · simp [RandDTree.maxDepth_ofDTree, firstBitTree, DTree.dictator_def, DTree.depth_node,
      DTree.depth_leaf]
  · intro q
    rw [isFauxDet_iff]
    intro A _ _
    have hnot : ¬ IsAdversarialInput (firstBitSearchFamily 2) (firstBitTree 2)
        (A.eval (firstBitTree 2).eval) := by
      rw [isAdversarialInput_iff]
      exact fun h => h.2 (eval_firstBitTree 2 _)
    rw [advSuccessProb_eq]
    simp [RandDTree.dist_ofDTree, hnot]

/-- Unconditional non-degenerate witness for `IsQuantumFauxDet` on `n = 2`. -/
theorem exists_nontrivial_isQuantumFauxDet :
    ∃ (R : SearchRel 2 Bool) (enc : Bool → XorReg 1) (𝒯 : RandDTree (Fin 2) Bool Bool),
      (∃ x₁ x₂ : BitString 2, ∀ y : Bool, ¬ (R x₁ y ∧ R x₂ y)) ∧
      𝒯.maxDepth = 1 ∧ ∀ q : ℝ, IsQuantumFauxDet R enc q 0 𝒯 := by
  let enc : Bool → XorReg 1 := fun a _ => if a then 1 else 0
  refine ⟨firstBitSearchFamily 2, enc, RandDTree.ofDTree (firstBitTree 2), ?_, ?_, ?_⟩
  · refine ⟨fun _ => false, fun _ => true, fun y hy => ?_⟩
    simp [firstBitSearchFamily] at hy
  · simp [RandDTree.maxDepth_ofDTree, firstBitTree, DTree.dictator_def, DTree.depth_node,
      DTree.depth_leaf]
  · intro q
    rw [isQuantumFauxDet_iff]
    intro W _ m _ 𝒬
    have hq0 : qAdvSuccessProb (firstBitSearchFamily 2) enc 𝒬 (firstBitTree 2) = 0 := by
      classical
      rw [qAdvSuccessProb_eq]
      refine Finset.sum_eq_zero fun p _ => ?_
      have hnot : ¬ IsAdversarialInput (firstBitSearchFamily 2) (firstBitTree 2) p.1 := by
        rw [isAdversarialInput_iff]
        exact fun h => h.2 (eval_firstBitTree 2 p.1)
      simp [hnot]
    rw [qAdvExpectedSuccessProb_eq]
    have hzero :
        (fun T : DTree (Fin 2) Bool Bool =>
          ((RandDTree.ofDTree (firstBitTree 2)).dist T).toReal *
            qAdvSuccessProb (firstBitSearchFamily 2) enc 𝒬 T) = fun _ => 0 := by
      funext T
      by_cases hT : T = firstBitTree 2
      · subst hT; simp [hq0]
      · simp [RandDTree.dist_ofDTree, PMF.pure_apply, hT]
    rw [hzero, tsum_zero]

private def firstBitVerifier : ∀ n : ℕ, Bool → DTree (Fin n) Bool Bool
  | 0, y => DTree.leaf (!y)
  | _ + 1, y => DTree.node ⟨0, Nat.zero_lt_succ _⟩ fun b => DTree.leaf (decide (y = b))

private lemma depth_firstBitVerifier_le (n : ℕ) (y : Bool) : (firstBitVerifier n y).depth ≤ 1 := by
  cases n with
  | zero => simp [firstBitVerifier, DTree.depth_leaf]
  | succ m => simp [firstBitVerifier, DTree.depth_node, DTree.depth_leaf]

private lemma eval_firstBitVerifier (n : ℕ) (y : Bool) (x : BitString n) :
    (firstBitVerifier n y).eval x = true ↔ firstBitSearchFamily n x y := by
  cases n with
  | zero =>
    simp [firstBitVerifier, firstBitSearchFamily, DTree.eval_leaf]
  | succ m =>
    simp [firstBitVerifier, firstBitSearchFamily, DTree.eval_node, DTree.eval_leaf]

/-- Unconditional non-degenerate joint witness for `HasVerifierDepth` and `IsRandSolver` (joint
hypotheses of `Theorem 22` and `theorem_5_quantitative`) on `n = 2`. -/
theorem exists_nontrivial_hasVerifierDepth_and_randSolver :
    ∃ (S : SearchRel 2 Bool) (R : RandDTree (Fin 2) Bool Bool),
      (∃ x₁ x₂ : BitString 2, ∀ y : Bool, ¬ (S x₁ y ∧ S x₂ y)) ∧
      HasVerifierDepth S 1 ∧ R.maxDepth ≤ 1 ∧ IsRandSolver S (1 / 3) R := by
  classical
  refine ⟨firstBitSearchFamily 2, RandDTree.ofDTree (firstBitTree 2), ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => false, fun _ => true, fun y hy => ?_⟩
    simp [firstBitSearchFamily] at hy
  · rw [hasVerifierDepth_iff]
    intro y
    exact ⟨firstBitVerifier 2 y, depth_firstBitVerifier_le 2 y,
      fun x _ => eval_firstBitVerifier 2 y x⟩
  · rw [RandDTree.maxDepth_ofDTree]; exact depth_firstBitTree_le 2
  · rw [isRandSolver_iff]; intro x _; rw [RandDTree.errorProb_ofDTree]
    simp [eval_firstBitTree 2 x]

/-- Unconditional non-degenerate witness showing `firstBitSearchFamily` simultaneously belongs to
`InFNP`, `InFBPP`, `InPseudoP`, `InFauxP`, and `InQFauxP` (for the standard `1`-bit XOR encoding).
-/
theorem exists_nontrivial_inFauxP_and_inQFauxP :
    ∃ (S : SearchFamily (fun _ => Bool)) (enc : ℕ → Bool → XorReg 1),
      (∀ n, 1 ≤ n → ∃ x₁ x₂ : BitString n, ∀ y : Bool, ¬ (S n x₁ y ∧ S n x₂ y)) ∧
      InFNP S ∧ InFBPP S ∧ InPseudoP S ∧ InFauxP S ∧ InQFauxP (fun _ => 1) enc S := by
  let enc : ∀ _n : ℕ, Bool → XorReg 1 := fun _ a _ => if a then 1 else 0
  have hpoly1 : IsPolyLog (fun _ => 1) :=
    isPolyLog_iff.mpr ⟨1, 0, zero_le_one, Filter.Eventually.of_forall fun _ => by simp⟩
  have hpseudo0 : ∀ n, IsPseudoDetSolver (firstBitSearchFamily n) 0
      (RandDTree.ofDTree (firstBitTree n)) := by
    intro n
    rw [isPseudoDetSolver_iff]
    intro x _
    refine ⟨(firstBitTree n).eval x, eval_firstBitTree n x, ?_⟩
    simp [RandDTree.dist_ofDTree]
  have hfaux : InFauxP firstBitSearchFamily := by
    apply inFauxP_of_negl_pseudoDet (fun _ => 1) (fun n => RandDTree.ofDTree (firstBitTree n))
      (fun _ => 0) hpoly1
    · intro n; rw [RandDTree.maxDepth_ofDTree]; exact depth_firstBitTree_le n
    · rw [isNegligible_iff]; intro c; exact Filter.Eventually.of_forall fun n => by positivity
    · exact Filter.Eventually.of_forall hpseudo0
  refine ⟨firstBitSearchFamily, enc, ?_, ?_, inFBPP_of_inFauxP hfaux, ?_, hfaux, ?_⟩
  · intro n hn
    have hn0 : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one hn
    refine ⟨fun _ => false, fun _ => true, fun y hy => ?_⟩
    simp [firstBitSearchFamily, hn0] at hy
  · rw [inFNP_iff]
    refine ⟨fun _ => 1, hpoly1, fun n => hasVerifierDepth_iff.mpr fun y =>
      ⟨firstBitVerifier n y, depth_firstBitVerifier_le n y,
        fun x _ => eval_firstBitVerifier n y x⟩⟩
  · rw [inPseudoP_iff]
    refine ⟨fun _ => 1, fun n => RandDTree.ofDTree (firstBitTree n), hpoly1, fun n => ?_⟩
    refine ⟨by rw [RandDTree.maxDepth_ofDTree]; exact depth_firstBitTree_le n, ?_⟩
    rw [isPseudoDetSolver_iff]
    intro x hx
    obtain ⟨y, hy, herr⟩ := isPseudoDetSolver_iff.mp (hpseudo0 n) x hx
    exact ⟨y, hy, herr.trans (by norm_num)⟩
  · rw [inQFauxP_iff]
    refine ⟨fun _ => 1, fun n => RandDTree.ofDTree (firstBitTree n), hpoly1,
      fun n => by rw [RandDTree.maxDepth_ofDTree]; exact depth_firstBitTree_le n,
      fun p _ => ⟨fun _ => 0, isNegligible_iff.mpr fun _ =>
        Filter.Eventually.of_forall fun _ => by positivity,
        Filter.Eventually.of_forall fun n => isQuantumFauxDet_iff.mpr fun W _ m _ 𝒬 => ?_⟩⟩
    have hq0 : qAdvSuccessProb (firstBitSearchFamily n) (enc n) 𝒬 (firstBitTree n) = 0 := by
      classical
      rw [qAdvSuccessProb_eq]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnot : ¬ IsAdversarialInput (firstBitSearchFamily n) (firstBitTree n) x.1 := by
        rw [isAdversarialInput_iff]
        exact fun h => h.2 (eval_firstBitTree n x.1)
      simp [hnot]
    rw [qAdvExpectedSuccessProb_eq]
    have hzero :
        (fun T : DTree (Fin n) Bool Bool =>
          ((RandDTree.ofDTree (firstBitTree n)).dist T).toReal *
            qAdvSuccessProb (firstBitSearchFamily n) (enc n) 𝒬 T) = fun _ => 0 := by
      funext T
      by_cases hT : T = firstBitTree n
      · subst hT; simp [hq0]
      · simp [RandDTree.dist_ofDTree, PMF.pure_apply, hT]
    rw [hzero, tsum_zero]

attribute [nolint defsWithUnderscore]
  findOneListTree findOneTupleTree findOneRandSampler findOneAdversaryAux findOneSamplerAdversary
  blockCoord blockParity notAllWrongParityRel notAllWrongParityRandSolver parityAdvInput
  parityRefuteAdversary notAllWrongParityBlocks notAllWrongParityFamily firstBitSearchFamily

end Papers.lipics_ccc_2026_39

end
