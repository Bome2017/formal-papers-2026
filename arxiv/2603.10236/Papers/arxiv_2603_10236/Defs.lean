module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Spallitta, Moshe Y. Vardi,
   "Extending CDCL-based Model Enumeration with Weights", arXiv:2603.10236,
   https://arxiv.org/abs/2603.10236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Weighted Model Enumeration: Core Definitions and Bounds

Core mathematical foundations for *Extending CDCL-based Model Enumeration with Weights*
(`arXiv:2603.10236`, Giuseppe Spallitta and Moshe Y. Vardi), built directly over the
canonical propositional CNF and declared-variable model-counting carriers in
`CslibFrontier.Logics.Propositional.CNF` and
`CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared`.

## Main definitions

* `Papers.arxiv_2603_10236.IsPosWeight`: positivity of a literal weight function
  `w : Literal V → ℝ` on a finite variable set `vars : Finset V` (`main.tex:170`).
* `Papers.arxiv_2603_10236.totalWeight`, `Papers.arxiv_2603_10236.wmeSet`,
  `Papers.arxiv_2603_10236.wmcValue`, `Papers.arxiv_2603_10236.thresholdWmeSet`,
  `Papers.arxiv_2603_10236.IsTopKModels`: multiplicative model weight, Weighted Model
  Enumeration (`main.tex:173-179`), Weighted Model Counting (`main.tex:183`), threshold WME
  (`main.tex:230`), and top-`k` WME (`main.tex:231`).
* `Papers.arxiv_2603_10236.bestVarWeight`, `Papers.arxiv_2603_10236.bestLitWeight`,
  `Papers.arxiv_2603_10236.partialWeight`, `Papers.arxiv_2603_10236.residualBound`,
  `Papers.arxiv_2603_10236.optimisticBound`, `Papers.arxiv_2603_10236.optimisticCompletion`:
  partial-assignment weights and optimistic residual bounds (`main.tex:287-302`).

## Main results

* `Papers.arxiv_2603_10236.wmeSet_unit_weights`,
  `Papers.arxiv_2603_10236.wmcValue_unit_weights`: WME generalizes AllSAT and WMC, matching
  `Cslib.Logic.PL.CNF.modelCountOn` at unit weights (`main.tex:180-184`).
* `Papers.arxiv_2603_10236.totalWeight_le_optimisticBound`,
  `Papers.arxiv_2603_10236.totalWeight_optimisticCompletion`: upper bound and tightness of
  `w(μ) · I_max(μ)` over all total completions `η ⊇ μ` (`main.tex:298-302`).
* `Papers.arxiv_2603_10236.log_totalWeight_eq_sum`,
  `Papers.arxiv_2603_10236.threshold_iff_log_ge`,
  `Papers.arxiv_2603_10236.optimisticBound_lt_iff_log_lt`: log-domain additive equivalence
  (Remark 1, `main.tex:237-244`).
-/

public section

namespace Papers.arxiv_2603_10236

open Cslib.Logic.PL

variable {V : Type*}

/-! ### Positive literal weights and best-polarity weights -/

/-- A literal weight function `w : Literal V → ℝ` is positive over `vars` when both polarities of
every variable in `vars` have strictly positive weight (`main.tex:170`). -/
def IsPosWeight (vars : Finset V) (w : Literal V → ℝ) : Prop :=
  ∀ v ∈ vars, ∀ b : Bool, 0 < w (v, b)

/-- Characterization of `IsPosWeight` as positivity on both polarities of each variable. -/
theorem isPosWeight_iff {vars : Finset V} {w : Literal V → ℝ} :
    IsPosWeight vars w ↔ ∀ v ∈ vars, ∀ b : Bool, 0 < w (v, b) := by
  rfl

/-- Positivity of `w (v, b)` for a variable `v ∈ vars`. -/
theorem IsPosWeight.pos {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {v : V} (hv : v ∈ vars) (b : Bool) : 0 < w (v, b) :=
  hw v hv b

/-- Positivity of `w l` for a literal `l` whose variable lies in `vars`. -/
theorem IsPosWeight.pos_lit {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {l : Literal V} (hl : l.1 ∈ vars) : 0 < w l := by
  obtain ⟨v, b⟩ := l
  exact hw v hl b

/-- Non-vanishing of `w l` for a literal `l` whose variable lies in `vars`. -/
theorem IsPosWeight.ne_zero_lit {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {l : Literal V} (hl : l.1 ∈ vars) : w l ≠ 0 :=
  (hw.pos_lit hl).ne'

/-- Positivity of `w` is preserved when restricting to a subset of variables. -/
theorem IsPosWeight.mono {s vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    (hsub : s ⊆ vars) : IsPosWeight s w :=
  fun v hv b ↦ hw v (hsub hv) b

/-- The maximum achievable weight `best(v) = max {w(v), w(¬v)}` of a variable (`main.tex:289`). -/
def bestVarWeight (w : Literal V → ℝ) (v : V) : ℝ :=
  max (w (v, true)) (w (v, false))

/-- Shorthand `best(ℓ) = best(var(ℓ))` for the best polarity weight of a literal's variable
(`main.tex:302`). -/
def bestLitWeight (w : Literal V → ℝ) (l : Literal V) : ℝ :=
  bestVarWeight w l.1

/-- Explicit max formula for `bestVarWeight`. -/
theorem bestVarWeight_eq_max (w : Literal V → ℝ) (v : V) :
    bestVarWeight w v = max (w (v, true)) (w (v, false)) := by
  rfl

/-- `bestLitWeight` depends only on the variable of the literal. -/
theorem bestLitWeight_eq_bestVarWeight (w : Literal V → ℝ) (l : Literal V) :
    bestLitWeight w l = bestVarWeight w l.1 := by
  rfl

/-- Negating a literal does not change its variable's best weight. -/
@[simp]
theorem bestLitWeight_negate (w : Literal V → ℝ) (l : Literal V) :
    bestLitWeight w l.negate = bestLitWeight w l := by
  rfl

/-- Every polarity of variable `v` has weight at most `bestVarWeight w v`. -/
theorem le_bestVarWeight (w : Literal V → ℝ) (v : V) (b : Bool) :
    w (v, b) ≤ bestVarWeight w v := by
  cases b
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- Every literal `l` has weight at most `bestLitWeight w l`. -/
theorem le_bestLitWeight (w : Literal V → ℝ) (l : Literal V) :
    w l ≤ bestLitWeight w l := by
  obtain ⟨v, b⟩ := l
  exact le_bestVarWeight w v b

/-- `bestVarWeight w v` is positive whenever `w` is positive on `vars` and `v ∈ vars`. -/
theorem bestVarWeight_pos {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {v : V} (hv : v ∈ vars) : 0 < bestVarWeight w v :=
  lt_of_lt_of_le (hw.pos hv true) (le_bestVarWeight w v true)

/-- `bestLitWeight w l` is positive whenever `w` is positive on `vars` and `l.1 ∈ vars`. -/
theorem bestLitWeight_pos {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {l : Literal V} (hl : l.1 ∈ vars) : 0 < bestLitWeight w l :=
  bestVarWeight_pos hw hl

/-- `bestVarWeight w v ≠ 0` under `IsPosWeight`. -/
theorem bestVarWeight_ne_zero {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {v : V} (hv : v ∈ vars) : bestVarWeight w v ≠ 0 :=
  (bestVarWeight_pos hw hv).ne'

/-- `bestLitWeight w l ≠ 0` under `IsPosWeight`. -/
theorem bestLitWeight_ne_zero {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {l : Literal V} (hl : l.1 ∈ vars) : bestLitWeight w l ≠ 0 :=
  (bestLitWeight_pos hw hl).ne'

/-- When both polarities of `v` have equal weight, `bestVarWeight w v` equals that common weight. -/
theorem bestVarWeight_eq_of_eq {w : Literal V → ℝ} {v : V} (h : w (v, true) = w (v, false)) :
    bestVarWeight w v = w (v, true) := by
  rw [bestVarWeight_eq_max, ← h, max_self]

/-! ### Total model weight and Weighted Model Enumeration (Definition 1) -/

/-- Multiplicative weight `w(η) = ∏_{v ∈ vars} w(v, η v)` of a total assignment `η` over `vars`
(`main.tex:176`). -/
def totalWeight (vars : Finset V) (w : Literal V → ℝ) (η : V → Bool) : ℝ :=
  ∏ v ∈ vars, w (v, η v)

/-- Product formula for `totalWeight`. -/
theorem totalWeight_eq_prod (vars : Finset V) (w : Literal V → ℝ) (η : V → Bool) :
    totalWeight vars w η = ∏ v ∈ vars, w (v, η v) := by
  rfl

/-- Total weight over the empty variable set is `1`. -/
@[simp]
theorem totalWeight_empty (w : Literal V → ℝ) (η : V → Bool) :
    totalWeight (∅ : Finset V) w η = 1 :=
  Finset.prod_empty

/-- Inserting a fresh variable multiplies `totalWeight` by the chosen literal weight. -/
theorem totalWeight_insert [DecidableEq V] {vars : Finset V} {v : V} (hv : v ∉ vars)
    (w : Literal V → ℝ) (η : V → Bool) :
    totalWeight (insert v vars) w η = w (v, η v) * totalWeight vars w η :=
  Finset.prod_insert hv

/-- Total weight splits multiplicatively across disjoint variable sets. -/
theorem totalWeight_union [DecidableEq V] {s t : Finset V} (hdisj : Disjoint s t)
    (w : Literal V → ℝ) (η : V → Bool) :
    totalWeight (s ∪ t) w η = totalWeight s w η * totalWeight t w η :=
  Finset.prod_union hdisj

/-- Total weight is strictly positive when `w` is positive on `vars`. -/
theorem totalWeight_pos {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    (η : V → Bool) : 0 < totalWeight vars w η :=
  Finset.prod_pos fun v hv ↦ hw.pos hv (η v)

/-- Total weight depends only on the values of `η` on `vars`. -/
theorem totalWeight_congr {vars : Finset V} {w : Literal V → ℝ} {η₁ η₂ : V → Bool}
    (h : ∀ v ∈ vars, η₁ v = η₂ v) : totalWeight vars w η₁ = totalWeight vars w η₂ :=
  Finset.prod_congr rfl fun v hv ↦ by rw [h v hv]

/-- Under unit weights `w ≡ 1`, every total assignment has weight `1`. -/
theorem totalWeight_unit {vars : Finset V} {w : Literal V → ℝ}
    (h : ∀ v ∈ vars, ∀ b : Bool, w (v, b) = 1) (η : V → Bool) :
    totalWeight vars w η = 1 :=
  Finset.prod_eq_one fun v hv ↦ h v hv (η v)

section FiniteModels

variable [DecidableEq V]

/-- Extend an assignment `τ : vars → Bool` on the declared variable set `vars` by `false` outside
`vars`, matching `Cslib.Logic.PL.CNF.modelCountOn`. -/
def extendOn (vars : Finset V) (τ : vars → Bool) (v : V) : Bool :=
  if h : v ∈ vars then τ ⟨v, h⟩ else false

/-- `extendOn` agrees with `τ` on every variable in `vars`. -/
theorem extendOn_of_mem {vars : Finset V} (τ : vars → Bool) {v : V} (hv : v ∈ vars) :
    extendOn vars τ v = τ ⟨v, hv⟩ := by
  exact dite_eq_left hv

/-- `extendOn` assigns `false` outside `vars`. -/
theorem extendOn_of_notMem {vars : Finset V} (τ : vars → Bool) {v : V} (hv : v ∉ vars) :
    extendOn vars τ v = false := by
  exact dite_eq_right hv

/-- Restricting `η` to `vars` and extending preserves evaluation of any formula over `vars`. -/
theorem eval_extendOn_restrict {F : CNF V} {vars : Finset V}
    (hvars : F.vars.toFinset ⊆ vars) (η : V → Bool) :
    F.eval (extendOn vars fun v ↦ η v) = F.eval η :=
  CNF.eval_congr fun _ hv ↦ extendOn_of_mem _ (hvars (List.mem_toFinset.mpr hv))

/-- Restricting `η` to `vars` and extending preserves `totalWeight`. -/
theorem totalWeight_extendOn_restrict (vars : Finset V) (w : Literal V → ℝ) (η : V → Bool) :
    totalWeight vars w (extendOn vars fun v ↦ η v) = totalWeight vars w η :=
  totalWeight_congr fun _ hv ↦ extendOn_of_mem _ hv

/-- The finite set of satisfying total assignments of `F` over the declared variables `vars`. -/
def modelsOn (F : CNF V) (vars : Finset V) : Finset (vars → Bool) :=
  Finset.univ.filter fun τ : vars → Bool ↦ F.eval (extendOn vars τ) = true

/-- Membership in `modelsOn F vars`. -/
theorem mem_modelsOn_iff {F : CNF V} {vars : Finset V} {τ : vars → Bool} :
    τ ∈ modelsOn F vars ↔ F.eval (extendOn vars τ) = true := by
  simp [modelsOn]

/-- The cardinality of `modelsOn F vars` equals `Cslib.Logic.PL.CNF.modelCountOn F vars`. -/
theorem card_modelsOn_eq_modelCountOn (F : CNF V) (vars : Finset V) :
    (modelsOn F vars).card = F.modelCountOn vars := by
  rfl

/-- **Definition 1 (Weighted Model Enumeration, `main.tex:173-179`)**: the set
`𝓜_w(F) = {(η, w(η)) | η ⊨ F}` of satisfying assignments paired with their multiplicative
weights. -/
noncomputable def wmeSet (F : CNF V) (vars : Finset V) (w : Literal V → ℝ) :
    Finset ((vars → Bool) × ℝ) := by
  classical
  exact (modelsOn F vars).image fun τ ↦ (τ, totalWeight vars w (extendOn vars τ))

/-- Membership characterization for `wmeSet`. -/
theorem mem_wmeSet_iff {F : CNF V} {vars : Finset V} {w : Literal V → ℝ}
    {p : (vars → Bool) × ℝ} :
    p ∈ wmeSet F vars w ↔
      F.eval (extendOn vars p.1) = true ∧ p.2 = totalWeight vars w (extendOn vars p.1) := by
  classical
  simp only [wmeSet, Finset.mem_image, mem_modelsOn_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨hτ, rfl⟩
  · rintro ⟨hF, h2⟩
    exact ⟨p.1, hF, Prod.ext rfl h2.symm⟩

/-- `wmeSet` has the same cardinality as `F.modelCountOn vars`. -/
theorem card_wmeSet (F : CNF V) (vars : Finset V) (w : Literal V → ℝ) :
    (wmeSet F vars w).card = F.modelCountOn vars := by
  classical
  rw [wmeSet, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
    card_modelsOn_eq_modelCountOn]

/-- **AllSAT specialization (`main.tex:182`)**: when `w(ℓ) = 1` for all literals over `vars`,
`wmeSet` assigns weight `1` to every satisfying assignment in `modelsOn F vars`. -/
theorem wmeSet_unit_weights {F : CNF V} {vars : Finset V} {w : Literal V → ℝ}
    (h : ∀ v ∈ vars, ∀ b : Bool, w (v, b) = 1) :
    wmeSet F vars w =
      (modelsOn F vars).image (fun τ ↦ (τ, (1 : ℝ))) := by
  classical
  ext ⟨τ, r⟩
  simp only [mem_wmeSet_iff, Finset.mem_image, mem_modelsOn_iff]
  constructor
  · rintro ⟨hF, hr⟩
    refine ⟨τ, hF, Prod.ext rfl ?_⟩
    rw [hr, totalWeight_unit h]
  · rintro ⟨τ', hF, hEq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
    exact ⟨hF, (totalWeight_unit h _).symm⟩

/-- **Weighted Model Counting (`main.tex:183`)**: the aggregate scalar weight
`∑_{η ⊨ F} w(η)`. -/
def wmcValue (F : CNF V) (vars : Finset V) (w : Literal V → ℝ) : ℝ :=
  ∑ τ ∈ modelsOn F vars, totalWeight vars w (extendOn vars τ)

/-- Sum formula for `wmcValue`. -/
theorem wmcValue_eq_sum (F : CNF V) (vars : Finset V) (w : Literal V → ℝ) :
    wmcValue F vars w = ∑ τ ∈ modelsOn F vars, totalWeight vars w (extendOn vars τ) := by
  rfl

/-- `wmcValue` equals the sum of the weight coordinates over `wmeSet`. -/
theorem wmcValue_eq_sum_wmeSet (F : CNF V) (vars : Finset V) (w : Literal V → ℝ) :
    wmcValue F vars w = ∑ p ∈ wmeSet F vars w, p.2 := by
  classical
  rw [wmcValue, wmeSet, Finset.sum_image]
  intro _ _ _ _ h
  exact (Prod.mk.inj h).1

/-- Under unit weights `w ≡ 1`, `wmcValue` recovers `F.modelCountOn vars`. -/
theorem wmcValue_unit_weights {F : CNF V} {vars : Finset V} {w : Literal V → ℝ}
    (h : ∀ v ∈ vars, ∀ b : Bool, w (v, b) = 1) :
    wmcValue F vars w = (F.modelCountOn vars : ℝ) := by
  rw [wmcValue, Finset.sum_congr rfl fun τ _ ↦ totalWeight_unit h (extendOn vars τ),
    Finset.sum_const, nsmul_eq_mul, mul_one, card_modelsOn_eq_modelCountOn]

/-- **Threshold WME (`main.tex:230`)**: the subset of `wmeSet` consisting of models whose weight
reaches at least the threshold `θ`. -/
noncomputable def thresholdWmeSet (F : CNF V) (vars : Finset V) (w : Literal V → ℝ) (θ : ℝ) :
    Finset ((vars → Bool) × ℝ) := by
  classical
  exact (wmeSet F vars w).filter fun p ↦ θ ≤ p.2

/-- Membership characterization for `thresholdWmeSet`. -/
theorem mem_thresholdWmeSet_iff {F : CNF V} {vars : Finset V} {w : Literal V → ℝ} {θ : ℝ}
    {p : (vars → Bool) × ℝ} :
    p ∈ thresholdWmeSet F vars w θ ↔
      F.eval (extendOn vars p.1) = true ∧
        p.2 = totalWeight vars w (extendOn vars p.1) ∧ θ ≤ p.2 := by
  classical
  simp only [thresholdWmeSet, Finset.mem_filter, mem_wmeSet_iff, and_assoc]

/-- Every threshold-qualifying weighted model belongs to `wmeSet`. -/
theorem thresholdWmeSet_subset_wmeSet (F : CNF V) (vars : Finset V) (w : Literal V → ℝ) (θ : ℝ) :
    thresholdWmeSet F vars w θ ⊆ wmeSet F vars w := by
  classical
  exact Finset.filter_subset _ _

/-- Two formulas that agree on every assignment of weight at least `θ` have identical
`thresholdWmeSet`s. -/
theorem thresholdWmeSet_congr {F₁ F₂ : CNF V} {vars : Finset V} {w : Literal V → ℝ} {θ : ℝ}
    (h : ∀ η : V → Bool, θ ≤ totalWeight vars w η → F₁.eval η = F₂.eval η) :
    thresholdWmeSet F₁ vars w θ = thresholdWmeSet F₂ vars w θ := by
  ext p
  simp only [mem_thresholdWmeSet_iff]
  constructor
  · rintro ⟨hF₁, h2, hθ⟩
    exact ⟨(h _ (h2 ▸ hθ)).symm.trans hF₁, h2, hθ⟩
  · rintro ⟨hF₂, h2, hθ⟩
    exact ⟨(h _ (h2 ▸ hθ)).trans hF₂, h2, hθ⟩

/-- **Top-`k` WME (`main.tex:231`)**: `T` is a valid top-`k` set of models of `F` over `vars` when
it consists of `min k |modelsOn F vars|` satisfying assignments whose weights dominate every
omitted satisfying assignment. -/
def IsTopKModels (F : CNF V) (vars : Finset V) (w : Literal V → ℝ) (k : ℕ)
    (T : Finset (vars → Bool)) : Prop :=
  T ⊆ modelsOn F vars ∧
    T.card = min k (modelsOn F vars).card ∧
    ∀ τ ∈ T, ∀ σ ∈ modelsOn F vars, σ ∉ T →
      totalWeight vars w (extendOn vars σ) ≤ totalWeight vars w (extendOn vars τ)

/-- Every formula admits a top-`k` model set for every `k : ℕ`. -/
theorem exists_isTopKModels (F : CNF V) (vars : Finset V) (w : Literal V → ℝ) (k : ℕ) :
    ∃ T : Finset (vars → Bool), IsTopKModels F vars w k T := by
  classical
  let score : (vars → Bool) → ℝ := fun τ ↦ totalWeight vars w (extendOn vars τ)
  let leBool : (vars → Bool) → (vars → Bool) → Bool := fun a b ↦ decide (score b ≤ score a)
  let L := (modelsOn F vars).toList.mergeSort leBool
  have hperm : L.Perm (modelsOn F vars).toList := List.mergeSort_perm _ _
  have hL_nodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hL_sorted : L.Pairwise (fun a b ↦ leBool a b = true) :=
    List.pairwise_mergeSort (le := leBool)
      (by
        intro a b c hab hbc
        simp only [leBool, decide_eq_true_eq] at hab hbc ⊢
        exact le_trans hbc hab)
      (by
        intro a b
        simp only [leBool, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (score b) (score a))
      _
  have hL_len : L.length = (modelsOn F vars).card := by
    rw [hperm.length_eq, Finset.length_toList]
  let Tlist := L.take k
  have hT_nodup : Tlist.Nodup := hL_nodup.take
  refine ⟨Tlist.toFinset, ?_, ?_, ?_⟩
  · intro τ hτ
    have hmem : τ ∈ L := List.mem_of_mem_take (List.mem_toFinset.mp hτ)
    exact Finset.mem_toList.mp (hperm.mem_iff.mp hmem)
  · rw [List.toFinset_card_of_nodup hT_nodup, List.length_take, hL_len]
  · intro τ hτ σ hσ hσT
    have hτ' : τ ∈ L.take k := List.mem_toFinset.mp hτ
    have hσ' : σ ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr hσ)
    have hσ_not_take : σ ∉ L.take k := fun h ↦ hσT (List.mem_toFinset.mpr h)
    have hsplit : L = L.take k ++ L.drop k := (List.take_append_drop k L).symm
    have hσ_drop : σ ∈ L.drop k := by
      have : σ ∈ L.take k ++ L.drop k := hsplit ▸ hσ'
      exact (List.mem_append.mp this).resolve_left hσ_not_take
    rw [hsplit] at hL_sorted
    have hle := (List.pairwise_append.mp hL_sorted).2.2 τ hτ' σ hσ_drop
    simpa only [leBool, decide_eq_true_eq] using hle

end FiniteModels

/-! ### Partial trails, partial weight, and optimistic residual bound -/

/-- The list of variables assigned along a partial trail `μ` (`main.tex:171`). -/
def trailVars (μ : List (Literal V)) : List V :=
  μ.map Prod.fst

/-- `trailVars` of the empty trail is empty. -/
@[simp]
theorem trailVars_nil : trailVars ([] : List (Literal V)) = [] := by
  rfl

/-- `trailVars` of a cons trail. -/
@[simp]
theorem trailVars_cons (l : Literal V) (μ : List (Literal V)) :
    trailVars (l :: μ) = l.1 :: trailVars μ := by
  rfl

/-- Membership in `trailVars`. -/
theorem mem_trailVars_iff {μ : List (Literal V)} {v : V} :
    v ∈ trailVars μ ↔ ∃ b : Bool, (v, b) ∈ μ := by
  simp only [trailVars, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨v', b, hmem, rfl⟩
    exact ⟨b, hmem⟩
  · rintro ⟨b, hmem⟩
    exact ⟨v, b, hmem, rfl⟩

/-- If `l ∈ μ`, then `l.1 ∈ trailVars μ`. -/
theorem fst_mem_trailVars {μ : List (Literal V)} {l : Literal V} (hl : l ∈ μ) :
    l.1 ∈ trailVars μ :=
  List.mem_map_of_mem hl

/-- A partial trail `μ` is valid over `vars` if it assigns each variable at most once and only
assigns variables belonging to `vars`. -/
def IsValidTrail (vars : Finset V) (μ : List (Literal V)) : Prop :=
  (trailVars μ).Nodup ∧ ∀ l ∈ μ, l.1 ∈ vars

/-- Characterization of `IsValidTrail`. -/
theorem isValidTrail_iff {vars : Finset V} {μ : List (Literal V)} :
    IsValidTrail vars μ ↔ (trailVars μ).Nodup ∧ ∀ l ∈ μ, l.1 ∈ vars := by
  rfl

/-- Validity is monotone in the declared variable set. -/
theorem IsValidTrail.mono {s t : Finset V} {μ : List (Literal V)}
    (h : IsValidTrail s μ) (hsub : s ⊆ t) : IsValidTrail t μ :=
  ⟨h.1, fun l hl ↦ hsub (h.2 l hl)⟩

/-- Every suffix of a valid trail is valid. -/
theorem IsValidTrail.of_append_right {vars : Finset V} {μ₁ μ₂ : List (Literal V)}
    (h : IsValidTrail vars (μ₁ ++ μ₂)) : IsValidTrail vars μ₂ := by
  refine ⟨?_, fun l hl ↦ h.2 l (List.mem_append_right _ hl)⟩
  have hnodup : (trailVars μ₁ ++ trailVars μ₂).Nodup := by
    simpa only [trailVars, List.map_append] using h.1
  exact (List.nodup_append.mp hnodup).2.1

/-- The empty trail is valid over any variable set. -/
@[simp]
theorem isValidTrail_nil (vars : Finset V) : IsValidTrail vars [] :=
  ⟨List.nodup_nil, fun _ h ↦ nomatch h⟩

/-- Characterization of validity for a cons trail `l :: μ`. -/
theorem isValidTrail_cons_iff {vars : Finset V} {l : Literal V} {μ : List (Literal V)} :
    IsValidTrail vars (l :: μ) ↔ l.1 ∈ vars ∧ l.1 ∉ trailVars μ ∧ IsValidTrail vars μ := by
  simp only [IsValidTrail, trailVars_cons, List.nodup_cons, List.mem_cons, forall_eq_or_imp]
  tauto

/-- Validity gives `Nodup` on `trailVars`. -/
theorem IsValidTrail.nodup_vars {vars : Finset V} {μ : List (Literal V)}
    (h : IsValidTrail vars μ) : (trailVars μ).Nodup :=
  h.1

/-- Validity gives `Nodup` on the literal list `μ`. -/
theorem IsValidTrail.nodup {vars : Finset V} {μ : List (Literal V)}
    (h : IsValidTrail vars μ) : μ.Nodup :=
  List.Nodup.of_map Prod.fst h.1

/-- Every literal in a valid trail has its variable in `vars`. -/
theorem IsValidTrail.mem_vars {vars : Finset V} {μ : List (Literal V)}
    (h : IsValidTrail vars μ) {l : Literal V} (hl : l ∈ μ) : l.1 ∈ vars :=
  h.2 l hl

/-- A valid trail assigns at most one polarity to each variable. -/
theorem IsValidTrail.polarity_unique {vars : Finset V} {μ : List (Literal V)}
    (h : IsValidTrail vars μ) {v : V} {b₁ b₂ : Bool}
    (h₁ : (v, b₁) ∈ μ) (h₂ : (v, b₂) ∈ μ) : b₁ = b₂ := by
  induction μ with
  | nil => simp at h₁
  | cons l μ ih =>
    obtain ⟨_, hnot, htail⟩ := isValidTrail_cons_iff.mp h
    rcases List.mem_cons.mp h₁ with h₁' | h₁' <;> rcases List.mem_cons.mp h₂ with h₂' | h₂'
    · exact (Prod.mk.inj (h₁'.trans h₂'.symm)).2
    · exact absurd (by simpa [← h₁'] using fst_mem_trailVars h₂') hnot
    · exact absurd (by simpa [← h₂'] using fst_mem_trailVars h₁') hnot
    · exact ih htail h₁' h₂'

/-- Validity is invariant under permutation of the trail. -/
theorem IsValidTrail.of_perm {vars : Finset V} {μ₁ μ₂ : List (Literal V)}
    (hperm : μ₁.Perm μ₂) (h : IsValidTrail vars μ₁) : IsValidTrail vars μ₂ :=
  ⟨(hperm.map Prod.fst).nodup_iff.mp h.1, fun l hl ↦ h.2 l (hperm.mem_iff.mpr hl)⟩

/-- Removing an element from a valid trail preserves validity. -/
theorem IsValidTrail.erase [DecidableEq V] {vars : Finset V} {μ : List (Literal V)}
    (h : IsValidTrail vars μ) (l : Literal V) : IsValidTrail vars (μ.erase l) := by
  refine ⟨?_, fun l' hl' ↦ h.2 l' (List.mem_of_mem_erase hl')⟩
  have hsub : (μ.erase l).Sublist μ := List.erase_sublist
  exact h.1.sublist (hsub.map Prod.fst)

/-- A total assignment `η` extends a partial trail `μ` (`η ⊇ μ`) if every literal in `μ` evaluates
to `true` under `η`. -/
def ExtendsTrail (η : V → Bool) (μ : List (Literal V)) : Prop :=
  ∀ l ∈ μ, Literal.eval η l = true

/-- Characterization of `ExtendsTrail`. -/
theorem extendsTrail_iff {η : V → Bool} {μ : List (Literal V)} :
    ExtendsTrail η μ ↔ ∀ l ∈ μ, Literal.eval η l = true := by
  rfl

/-- Every total assignment extends the empty trail. -/
@[simp]
theorem extendsTrail_nil (η : V → Bool) : ExtendsTrail η [] :=
  fun _ h ↦ nomatch h

/-- Extending `l :: μ` means satisfying `l` and extending `μ`. -/
theorem extendsTrail_cons_iff {η : V → Bool} {l : Literal V} {μ : List (Literal V)} :
    ExtendsTrail η (l :: μ) ↔ η l.1 = l.2 ∧ ExtendsTrail η μ := by
  simp only [ExtendsTrail, List.mem_cons, forall_eq_or_imp, Literal.eval_eq_true_iff]

/-- If `η` extends `μ` and `(v, b) ∈ μ`, then `η v = b`. -/
theorem ExtendsTrail.apply_eq {η : V → Bool} {μ : List (Literal V)} (h : ExtendsTrail η μ)
    {v : V} {b : Bool} (hl : (v, b) ∈ μ) : η v = b :=
  (Literal.eval_eq_true_iff η (v, b)).mp (h (v, b) hl)

/-- Extending a larger trail implies extending any subset trail. -/
theorem ExtendsTrail.of_subset {η : V → Bool} {μ₁ μ₂ : List (Literal V)}
    (hsub : ∀ l ∈ μ₁, l ∈ μ₂) (h : ExtendsTrail η μ₂) : ExtendsTrail η μ₁ :=
  fun l hl ↦ h l (hsub l hl)

/-- Extending a trail is invariant under permutation. -/
theorem ExtendsTrail.of_perm {η : V → Bool} {μ₁ μ₂ : List (Literal V)}
    (hperm : μ₁.Perm μ₂) (h : ExtendsTrail η μ₁) : ExtendsTrail η μ₂ :=
  fun l hl ↦ h l (hperm.mem_iff.mpr hl)

/-- Partial assignment weight `w(μ) = ∏_{ℓ ∈ μ} w(ℓ)` (`main.tex:360`). -/
def partialWeight (w : Literal V → ℝ) (μ : List (Literal V)) : ℝ :=
  (μ.map w).prod

/-- Partial weight of the empty trail is `1`. -/
@[simp]
theorem partialWeight_nil (w : Literal V → ℝ) : partialWeight w [] = 1 := by
  rfl

/-- Partial weight of a cons trail multiplies by `w l`. -/
@[simp]
theorem partialWeight_cons (w : Literal V → ℝ) (l : Literal V) (μ : List (Literal V)) :
    partialWeight w (l :: μ) = w l * partialWeight w μ := by
  rfl

/-- Partial weight of an appended trail is the product of partial weights. -/
theorem partialWeight_append (w : Literal V → ℝ) (μ₁ μ₂ : List (Literal V)) :
    partialWeight w (μ₁ ++ μ₂) = partialWeight w μ₁ * partialWeight w μ₂ := by
  simp only [partialWeight, List.map_append, List.prod_append]

/-- Partial weight is invariant under permutation of the trail. -/
theorem partialWeight_perm {μ₁ μ₂ : List (Literal V)} (hperm : μ₁.Perm μ₂) (w : Literal V → ℝ) :
    partialWeight w μ₁ = partialWeight w μ₂ :=
  (hperm.map w).prod_eq

/-- Partial weight of a valid trail is strictly positive under `IsPosWeight`. -/
theorem partialWeight_pos {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {μ : List (Literal V)} (hμ : IsValidTrail vars μ) : 0 < partialWeight w μ := by
  induction μ with
  | nil => simp
  | cons l μ ih =>
    obtain ⟨hl, _, htail⟩ := isValidTrail_cons_iff.mp hμ
    rw [partialWeight_cons]
    exact mul_pos (hw.pos_lit hl) (ih htail)

/-- Erasing a literal `l ∈ μ` divides `partialWeight w μ` by `w l` (`main.tex:328`). -/
theorem partialWeight_erase [DecidableEq V] {w : Literal V → ℝ} {μ : List (Literal V)}
    {l : Literal V} (hl : l ∈ μ) (hwl : w l ≠ 0) :
    partialWeight w (μ.erase l) = partialWeight w μ / w l := by
  have hperm : (l :: μ.erase l).Perm μ := (List.perm_cons_erase hl).symm
  have hprod : w l * partialWeight w (μ.erase l) = partialWeight w μ := by
    rw [← partialWeight_cons, partialWeight_perm hperm]
  exact eq_div_of_mul_eq hwl (by linarith)

/-! ### Log-domain identities independent of decidable equality -/

/-- `log(best(v)) = max(log w(v), log w(¬v))` for positive literal weights. -/
theorem log_bestVarWeight_eq_max {w : Literal V → ℝ} {v : V}
    (ht : 0 < w (v, true)) (hf : 0 < w (v, false)) :
    Real.log (bestVarWeight w v) = max (Real.log (w (v, true))) (Real.log (w (v, false))) := by
  rw [bestVarWeight_eq_max]
  rcases le_total (w (v, false)) (w (v, true)) with h | h
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hf h)]
  · rw [max_eq_right h, max_eq_right (Real.log_le_log ht h)]

/-- **Remark 1 (`main.tex:243`)**: logarithm turns multiplicative total weights into additive
sums. -/
theorem log_totalWeight_eq_sum {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    (η : V → Bool) :
    Real.log (totalWeight vars w η) = ∑ v ∈ vars, Real.log (w (v, η v)) := by
  rw [totalWeight, Real.log_prod fun v hv ↦ (hw.pos hv (η v)).ne']

/-- Logarithm turns `partialWeight w μ` into the sum of log-literal weights along `μ`. -/
theorem log_partialWeight_eq_sum {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {μ : List (Literal V)} (hμ : IsValidTrail vars μ) :
    Real.log (partialWeight w μ) = (μ.map fun l ↦ Real.log (w l)).sum := by
  induction μ with
  | nil => simp
  | cons l μ ih =>
    obtain ⟨hl, _, htail⟩ := isValidTrail_cons_iff.mp hμ
    rw [partialWeight_cons, Real.log_mul (hw.ne_zero_lit hl) (partialWeight_pos hw htail).ne',
      List.map_cons, List.sum_cons, ih htail]

/-- **Remark 1 (`main.tex:243`)**: threshold testing `w(η) ≥ θ` is equivalent to the additive
log-domain inequality `∑ log w(ℓ) ≥ log θ`. -/
theorem threshold_iff_log_ge {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {θ : ℝ} (hθ : 0 < θ) (η : V → Bool) :
    θ ≤ totalWeight vars w η ↔ Real.log θ ≤ ∑ v ∈ vars, Real.log (w (v, η v)) := by
  rw [← log_totalWeight_eq_sum hw η, Real.log_le_log_iff hθ (totalWeight_pos hw η)]

section ResidualBounds

variable [DecidableEq V]

/-- Optimistic residual bound `I_max(μ) = ∏_{v ∈ vars \ vars(μ)} best(v)` (`main.tex:295`). -/
def residualBound (vars : Finset V) (w : Literal V → ℝ) (μ : List (Literal V)) : ℝ :=
  ∏ v ∈ vars \ (trailVars μ).toFinset, bestVarWeight w v

/-- Product formula for `residualBound`. -/
theorem residualBound_eq_prod (vars : Finset V) (w : Literal V → ℝ) (μ : List (Literal V)) :
    residualBound vars w μ = ∏ v ∈ vars \ (trailVars μ).toFinset, bestVarWeight w v := by
  rfl

/-- Residual bound of the empty trail is the product of all `bestVarWeight`s (`main.tex:313`). -/
@[simp]
theorem residualBound_nil (vars : Finset V) (w : Literal V → ℝ) :
    residualBound vars w [] = ∏ v ∈ vars, bestVarWeight w v := by
  simp [residualBound]

/-- Residual bound is invariant under permutation of the trail. -/
theorem residualBound_perm {μ₁ μ₂ : List (Literal V)} (hperm : μ₁.Perm μ₂)
    (vars : Finset V) (w : Literal V → ℝ) :
    residualBound vars w μ₁ = residualBound vars w μ₂ := by
  have hfin : (trailVars μ₁).toFinset = (trailVars μ₂).toFinset := by
    ext v
    simp only [List.mem_toFinset]
    exact (hperm.map Prod.fst).mem_iff
  simp only [residualBound, hfin]

/-- Residual bound is strictly positive under `IsPosWeight`. -/
theorem residualBound_pos {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    (μ : List (Literal V)) : 0 < residualBound vars w μ :=
  Finset.prod_pos fun _ hv ↦ bestVarWeight_pos hw (Finset.mem_sdiff.mp hv).1

/-- Assigning a fresh literal `l` removes `best(l)` from `residualBound` (`main.tex:321`). -/
theorem residualBound_cons {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {μ : List (Literal V)} {l : Literal V} (hl : l.1 ∈ vars) (hnot : l.1 ∉ trailVars μ) :
    residualBound vars w (l :: μ) = residualBound vars w μ / bestLitWeight w l := by
  have hmem : l.1 ∈ vars \ (trailVars μ).toFinset :=
    Finset.mem_sdiff.mpr ⟨hl, by simpa using hnot⟩
  have hset : vars \ (trailVars (l :: μ)).toFinset = (vars \ (trailVars μ).toFinset).erase l.1 := by
    ext v
    simp only [trailVars_cons, List.toFinset_cons, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_erase, not_or]
    tauto
  have hmul :
      bestLitWeight w l * residualBound vars w (l :: μ) = residualBound vars w μ := by
    rw [residualBound, hset, bestLitWeight_eq_bestVarWeight, Finset.mul_prod_erase _ _ hmem,
      ← residualBound_eq_prod]
  exact eq_div_of_mul_eq (bestLitWeight_ne_zero hw hl) (by rw [mul_comm, hmul])

/-- Unassigning a literal `l ∈ μ` from a valid trail multiplies `residualBound` by `best(l)`
(`main.tex:329`). -/
theorem residualBound_erase {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {μ : List (Literal V)} (hμ : IsValidTrail vars μ) {l : Literal V} (hl : l ∈ μ) :
    residualBound vars w (μ.erase l) = residualBound vars w μ * bestLitWeight w l := by
  have hperm : (l :: μ.erase l).Perm μ := (List.perm_cons_erase hl).symm
  have hvalid : IsValidTrail vars (l :: μ.erase l) := hμ.of_perm hperm.symm
  obtain ⟨hlv, hnot, _⟩ := isValidTrail_cons_iff.mp hvalid
  have hstep := residualBound_cons hw hlv hnot
  rw [residualBound_perm hperm] at hstep
  have hne := bestLitWeight_ne_zero hw hlv
  rw [hstep]
  field_simp

/-- The optimistic upper bound `w(μ) · I_max(μ)` on any total completion of `μ`
(`main.tex:300`). -/
def optimisticBound (vars : Finset V) (w : Literal V → ℝ) (μ : List (Literal V)) : ℝ :=
  partialWeight w μ * residualBound vars w μ

/-- Product characterization of `optimisticBound`. -/
theorem optimisticBound_eq (vars : Finset V) (w : Literal V → ℝ) (μ : List (Literal V)) :
    optimisticBound vars w μ = partialWeight w μ * residualBound vars w μ := by
  rfl

/-- Optimistic bound of the empty trail is `∏ v ∈ vars, bestVarWeight w v`. -/
@[simp]
theorem optimisticBound_nil (vars : Finset V) (w : Literal V → ℝ) :
    optimisticBound vars w [] = ∏ v ∈ vars, bestVarWeight w v := by
  simp [optimisticBound]

/-- Optimistic bound is invariant under permutation of the trail. -/
theorem optimisticBound_perm {μ₁ μ₂ : List (Literal V)} (hperm : μ₁.Perm μ₂)
    (vars : Finset V) (w : Literal V → ℝ) :
    optimisticBound vars w μ₁ = optimisticBound vars w μ₂ := by
  rw [optimisticBound, optimisticBound, partialWeight_perm hperm, residualBound_perm hperm]

/-- Optimistic bound of a valid trail is strictly positive under `IsPosWeight`. -/
theorem optimisticBound_pos {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {μ : List (Literal V)} (hμ : IsValidTrail vars μ) : 0 < optimisticBound vars w μ :=
  mul_pos (partialWeight_pos hw hμ) (residualBound_pos hw μ)

/-- Extending a valid trail by a fresh literal multiplies the optimistic bound by
`w(l) / best(l) ≤ 1`, so it never increases the bound. -/
theorem optimisticBound_cons_le {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    {μ : List (Literal V)} (hμ : IsValidTrail vars μ) {l : Literal V}
    (hl : l.1 ∈ vars) (hnot : l.1 ∉ trailVars μ) :
    optimisticBound vars w (l :: μ) ≤ optimisticBound vars w μ := by
  rw [optimisticBound, partialWeight_cons, residualBound_cons hw hl hnot, optimisticBound]
  have hbest_pos : 0 < bestLitWeight w l := bestLitWeight_pos hw hl
  have hpw_pos : 0 < partialWeight w μ := partialWeight_pos hw hμ
  have hres_pos : 0 < residualBound vars w μ := residualBound_pos hw μ
  have hle : w l ≤ bestLitWeight w l := le_bestLitWeight w l
  have hratio : w l / bestLitWeight w l ≤ 1 := (div_le_one hbest_pos).mpr hle
  calc
    w l * partialWeight w μ * (residualBound vars w μ / bestLitWeight w l)
      = (w l / bestLitWeight w l) * (partialWeight w μ * residualBound vars w μ) := by ring
    _ ≤ 1 * (partialWeight w μ * residualBound vars w μ) :=
        mul_le_mul_of_nonneg_right hratio (mul_pos hpw_pos hres_pos).le
    _ = partialWeight w μ * residualBound vars w μ := one_mul _

/-- If removing `l` strictly increases the optimistic bound, then `w(l) < best(l)`. -/
theorem weight_lt_bestLitWeight_of_optimisticBound_lt {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)}
    {l : Literal V} (hl : l.1 ∈ vars) (hnot : l.1 ∉ trailVars μ)
    (hlt : optimisticBound vars w (l :: μ) < optimisticBound vars w μ) :
    w l < bestLitWeight w l := by
  by_contra hge
  push Not at hge
  have heq : w l = bestLitWeight w l := le_antisymm (le_bestLitWeight w l) hge
  have hsame : optimisticBound vars w (l :: μ) = optimisticBound vars w μ := by
    rw [optimisticBound, partialWeight_cons, residualBound_cons hw hl hnot, optimisticBound, heq]
    have hne : bestLitWeight w l ≠ 0 := bestLitWeight_ne_zero hw hl
    field_simp
  exact (ne_of_lt hlt) hsame

/-- Exact factorization of `totalWeight` along the assigned and unassigned variables of a valid
trail (`main.tex:366-367`). -/
theorem totalWeight_eq_partialWeight_mul_unassigned {vars : Finset V} {w : Literal V → ℝ}
    {μ : List (Literal V)} (hμ : IsValidTrail vars μ) {η : V → Bool}
    (hη : ExtendsTrail η μ) :
    totalWeight vars w η =
      partialWeight w μ * ∏ v ∈ vars \ (trailVars μ).toFinset, w (v, η v) := by
  have hsub : (trailVars μ).toFinset ⊆ vars := by
    intro v hv
    obtain ⟨b, hb⟩ := mem_trailVars_iff.mp (List.mem_toFinset.mp hv)
    exact hμ.mem_vars hb
  have hsplit : totalWeight vars w η =
      (∏ v ∈ (trailVars μ).toFinset, w (v, η v)) *
        ∏ v ∈ vars \ (trailVars μ).toFinset, w (v, η v) := by
    rw [totalWeight, ← Finset.prod_sdiff hsub, mul_comm]
  rw [hsplit]
  congr 1
  clear hsplit hsub
  induction μ with
  | nil => simp
  | cons l μ ih =>
    obtain ⟨_, hnot, htail⟩ := isValidTrail_cons_iff.mp hμ
    obtain ⟨hlη, hηtail⟩ := extendsTrail_cons_iff.mp hη
    have hnot' : l.1 ∉ (trailVars μ).toFinset := by simpa using hnot
    rw [trailVars_cons, List.toFinset_cons, Finset.prod_insert hnot', partialWeight_cons,
      ih htail hηtail]
    obtain ⟨v, b⟩ := l
    simp only at hlη ⊢
    rw [hlη]

/-- **Upper-bound invariant (`main.tex:299-301`, Proposition 1 core)**: every total completion `η`
of a valid partial trail `μ` has weight at most `w(μ) · I_max(μ)`. -/
theorem totalWeight_le_optimisticBound {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ)
    {η : V → Bool} (hη : ExtendsTrail η μ) :
    totalWeight vars w η ≤ optimisticBound vars w μ := by
  rw [totalWeight_eq_partialWeight_mul_unassigned hμ hη, optimisticBound, residualBound]
  refine mul_le_mul_of_nonneg_left ?_ (partialWeight_pos hw hμ).le
  exact Finset.prod_le_prod₀
    (fun _ hv ↦ (hw.pos (Finset.mem_sdiff.mp hv).1 (η _)).le)
    (fun v _ ↦ le_bestVarWeight w v (η v))

/-- The optimistic total completion of a partial trail `μ`: agrees with `μ` on all assigned
variables and picks a weight-maximizing polarity on every unassigned variable. -/
noncomputable def optimisticCompletion (w : Literal V → ℝ) (μ : List (Literal V)) (v : V) :
    Bool := by
  classical
  exact if (v, true) ∈ μ then true
    else if (v, false) ∈ μ then false
    else decide (w (v, false) ≤ w (v, true))

/-- The optimistic completion extends any valid partial trail `μ`. -/
theorem optimisticCompletion_extends {vars : Finset V} (w : Literal V → ℝ)
    {μ : List (Literal V)} (hμ : IsValidTrail vars μ) :
    ExtendsTrail (optimisticCompletion w μ) μ := by
  classical
  intro l hl
  obtain ⟨v, b⟩ := l
  rw [Literal.eval_eq_true_iff]
  cases b
  · have hnot : (v, true) ∉ μ := fun ht ↦ Bool.noConfusion (hμ.polarity_unique ht hl)
    simp [optimisticCompletion, hnot, hl]
  · simp [optimisticCompletion, hl]

/-- On any unassigned variable, the optimistic completion achieves `bestVarWeight`. -/
theorem weight_optimisticCompletion_of_notMem {w : Literal V → ℝ} {μ : List (Literal V)}
    {v : V} (hv : v ∉ trailVars μ) :
    w (v, optimisticCompletion w μ v) = bestVarWeight w v := by
  classical
  have ht : (v, true) ∉ μ := fun h ↦ hv (fst_mem_trailVars h)
  have hf : (v, false) ∉ μ := fun h ↦ hv (fst_mem_trailVars h)
  simp only [optimisticCompletion, ht, hf, ↓reduceIte, bestVarWeight]
  by_cases hle : w (v, false) ≤ w (v, true)
  · simp [hle]
  · simp [hle, le_of_not_ge hle]

/-- **Tightness of the optimistic bound**: the optimistic completion of any valid trail `μ`
achieves weight exactly `w(μ) · I_max(μ)`. -/
theorem totalWeight_optimisticCompletion {vars : Finset V} (w : Literal V → ℝ)
    {μ : List (Literal V)} (hμ : IsValidTrail vars μ) :
    totalWeight vars w (optimisticCompletion w μ) = optimisticBound vars w μ := by
  rw [totalWeight_eq_partialWeight_mul_unassigned hμ (optimisticCompletion_extends w hμ),
    optimisticBound, residualBound]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hnot : v ∉ trailVars μ := by
    have := (Finset.mem_sdiff.mp hv).2
    simpa using this
  exact weight_optimisticCompletion_of_notMem hnot

/-! ### Log-domain identities for residual and optimistic bounds (Remark 1, `main.tex:237-244`) -/

/-- Logarithm turns `residualBound` into the sum of maximal log-weights over unassigned
variables. -/
theorem log_residualBound_eq_sum {vars : Finset V} {w : Literal V → ℝ} (hw : IsPosWeight vars w)
    (μ : List (Literal V)) :
    Real.log (residualBound vars w μ) =
      ∑ v ∈ vars \ (trailVars μ).toFinset,
        max (Real.log (w (v, true))) (Real.log (w (v, false))) := by
  rw [residualBound,
    Real.log_prod fun _ hv ↦ bestVarWeight_ne_zero hw (Finset.mem_sdiff.mp hv).1]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hv' := (Finset.mem_sdiff.mp hv).1
  exact log_bestVarWeight_eq_max (hw.pos hv' true) (hw.pos hv' false)

/-- Logarithm turns `optimisticBound` into the additive sum of assigned log-weights and maximal
unassigned log-weights. -/
theorem log_optimisticBound_eq_sum {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ) :
    Real.log (optimisticBound vars w μ) =
      (μ.map fun l ↦ Real.log (w l)).sum +
        ∑ v ∈ vars \ (trailVars μ).toFinset,
          max (Real.log (w (v, true))) (Real.log (w (v, false))) := by
  rw [optimisticBound, Real.log_mul (partialWeight_pos hw hμ).ne' (residualBound_pos hw μ).ne',
    log_partialWeight_eq_sum hw hμ, log_residualBound_eq_sum hw μ]

/-- **Remark 1 (`main.tex:243`)**: weight-pruning `w(μ) · I_max(μ) < θ` is equivalent to the
additive log-domain inequality. -/
theorem optimisticBound_lt_iff_log_lt {vars : Finset V} {w : Literal V → ℝ}
    (hw : IsPosWeight vars w) {μ : List (Literal V)} (hμ : IsValidTrail vars μ)
    {θ : ℝ} (hθ : 0 < θ) :
    optimisticBound vars w μ < θ ↔
      (μ.map fun l ↦ Real.log (w l)).sum +
        ∑ v ∈ vars \ (trailVars μ).toFinset,
          max (Real.log (w (v, true))) (Real.log (w (v, false))) < Real.log θ := by
  rw [← log_optimisticBound_eq_sum hw hμ, Real.log_lt_log_iff (optimisticBound_pos hw hμ) hθ]

end ResidualBounds

end Papers.arxiv_2603_10236
