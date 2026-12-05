module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristhian Garay-López, Johana
   Luviano-Flores, Carla Valencia-Negrete, "Elementary solutions of ordinary tropical
   differential equations, and vanishing orders of solutions of algebraic differential
   equations", arXiv:2606.21829v1 (https://arxiv.org/abs/2606.21829). Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21829.Elementary

/-!
# Tropical Partition-Sums, Polynomialization, and Hahn Tail Finiteness

This module formalizes §5.4 of the paper (`GLV.tex:1268-1398`): the degree-multiset bijection
for `Δ_S|_P(w)`, tropical partition-sums `TropPartitionSum`, their bend loci and extreme examples,
polynomialization `Π(σ)` and polynomial-type equivalence `V(σ) = V(Π(σ)) ↔ V(σ).Finite`,
sufficient criterion for `V(σ) = V(Π(σ))`, and the repaired `Ω(S)` criterion for finiteness of
minimal Hahn solutions of order `∉ [k - 1]`.

## Main declarations

- `realDeltaW`, `degMultiset`, `deltaAtEquiv`
- `TropPartitionSum`, `TropPartitionSum.termVal`, `TropPartitionSum.eval`,
  `TropPartitionSum.partMultiset`, `TropPartitionSum.bendLocus`, `TropPartitionSum.hypersurface`,
  `TropPartitionSum.minimizingSet`, `TropPartitionSum.IsIrrelevant`
- `TropPartitionSum.polyCoeffInt`, `TropPartitionSum.polyTerm`, `TropPartitionSum.polyEval`,
  `TropPartitionSum.polyBendLocus`, `TropPartitionSum.polyEval_eq_eval`
- `TropPartitionSum.IsOfPolynomialType`, `TropPartitionSum.isOfPolynomialType_iff_finite`,
  `TropPartitionSum.isOfPolynomialType_of_forall_not_degSliceVanishes`
- `supportPartitionSum`, `supportPartitionSumEquiv`, `range_supportPartitionSum_eq`,
  `range_supportPartitionSum_eq_of_degMultiset_eq`,
  `range_inf_realDeltaW_eq_of_degMultiset_eq`, `range_bendLocus_realDeltaW_eq_of_degMultiset_eq`
- `omegaLocus`, `hahnTailElemSol_finite_of_notMem_omegaLocus`
-/

public section

namespace Papers.arxiv_2606_21829

open HahnSeries

/-! ### 1. Degree-multiset bijection for `Δ_S|_P(w)` -/

section DegreeMultiset

/-- Real-variable evaluation `Δ_{S,∅}|_P(w)` (`eq:disc:specialization`). -/
noncomputable def realDeltaW (S : SupportSet) (P : S.monomials → ℤ) (w : ℝ)
    (M : S.monomials) : WithTop ℝ :=
  ((P M : ℝ) : WithTop ℝ) +
    (((kWeight S.k M.1 : ℝ) + (diffDeg M.1 : ℝ) * w : ℝ) : WithTop ℝ)

@[simp]
theorem realDeltaW_apply (S : SupportSet) (P : S.monomials → ℤ) (w : ℝ) (M : S.monomials) :
    realDeltaW S P w M =
      ((P M : ℝ) : WithTop ℝ) +
        (((kWeight S.k M.1 : ℝ) + (diffDeg M.1 : ℝ) * w : ℝ) : WithTop ℝ) := by
  rfl

/-- Degree multiset `[|deg(M) : M ∈ S|]` (`GLV.tex:1278`). -/
def degMultiset (S : SupportSet) : Multiset ℕ :=
  S.monomials.val.map diffDeg

/-- Explicit parameter bijection `ℤ_S ≃ (S → ℤ)` mapping `P ↦ (|M|_k + a_M)_{M ∈ S}`
(`Prop L1280-1302`). -/
def deltaAtEquiv (S : SupportSet) : (S.monomials → ℤ) ≃ (S.monomials → ℤ) where
  toFun P M := kWeight S.k M.1 + P M
  invFun α M := α M - kWeight S.k M.1
  left_inv _ := funext fun _ ↦ add_sub_cancel_left _ _
  right_inv _ := funext fun _ ↦ add_sub_cancel _ _

theorem deltaAtEquiv_apply (S : SupportSet) (P : S.monomials → ℤ) (M : S.monomials) :
    deltaAtEquiv S P M = kWeight S.k M.1 + P M := by
  rfl

theorem deltaAtEquiv_symm_apply (S : SupportSet) (α : S.monomials → ℤ) (M : S.monomials) :
    (deltaAtEquiv S).symm α M = α M - kWeight S.k M.1 := by
  rfl

/-- `Δ_S|_P(w)` sweeps out all expressions `min_M (α_M + deg(M) w)` bijectively as `P` varies
over `ℤ_S`, hence depends only on the degree multiset `degMultiset S` (`Prop L1280`). -/
theorem realDeltaW_eq_deltaAtEquiv (S : SupportSet) (P : S.monomials → ℤ) (w : ℝ)
    (M : S.monomials) :
    realDeltaW S P w M =
      (((deltaAtEquiv S P M : ℝ) + (diffDeg M.1 : ℝ) * w : ℝ) : WithTop ℝ) := by
  rw [realDeltaW_apply, deltaAtEquiv_apply, ← WithTop.coe_add]
  congr 1; push_cast; ring

end DegreeMultiset

/-! ### 2. Tropical partition-sums, extreme cases, and polynomialization -/

section PartitionSums

/-- A tropical partition-sum `σ(x) = ⨁_{i=1}^s a_i ⊙ x^{λ_i}` (`Def L1306-1313`) with
`a_i ∈ ℤ` and partition exponents `λ_1 ≥ ... ≥ λ_s > 0`. -/
@[ext]
structure TropPartitionSum where
  /-- Number of terms `s > 0`. -/
  s : ℕ
  /-- Positivity of the number of terms. -/
  hs : 0 < s
  /-- Integer coefficients `a_i`. -/
  coeff : Fin s → ℤ
  /-- Positive partition exponents `λ_i > 0`. -/
  part : Fin s → ℕ
  /-- Every exponent is positive. -/
  part_pos : ∀ i, 0 < part i
  /-- Exponents are ordered `λ_0 ≥ λ_1 ≥ ... ≥ λ_{s-1}`. -/
  part_antitone : Antitone part

namespace TropPartitionSum

/-- Single term `a_i + λ_i * x` in `WithTop ℝ`. -/
noncomputable def termVal (σ : TropPartitionSum) (x : WithTop ℝ) (i : Fin σ.s) : WithTop ℝ :=
  match x with
  | ⊤ => ⊤
  | (r : ℝ) => (((σ.coeff i : ℝ) + (σ.part i : ℝ) * r : ℝ) : WithTop ℝ)

theorem termVal_top (σ : TropPartitionSum) (i : Fin σ.s) : σ.termVal ⊤ i = ⊤ := by
  rfl

theorem termVal_coe (σ : TropPartitionSum) (r : ℝ) (i : Fin σ.s) :
    σ.termVal (r : WithTop ℝ) i =
      (((σ.coeff i : ℝ) + (σ.part i : ℝ) * r : ℝ) : WithTop ℝ) := by
  rfl

/-- Evaluation map `ev_σ : 𝕋 → 𝕋` of a tropical partition-sum. -/
noncomputable def eval (σ : TropPartitionSum) (x : WithTop ℝ) : WithTop ℝ :=
  Finset.univ.inf (σ.termVal x)

theorem eval_def (σ : TropPartitionSum) (x : WithTop ℝ) :
    σ.eval x = Finset.univ.inf (σ.termVal x) := by
  rfl

/-- Set of distinct exponents `deg(λ) = { λ_i | i ∈ Fin s }`. -/
def degSet (σ : TropPartitionSum) : Finset ℕ :=
  Finset.univ.image σ.part

theorem degSet_def (σ : TropPartitionSum) : σ.degSet = Finset.univ.image σ.part := by
  rfl

@[simp]
theorem mem_degSet_iff {σ : TropPartitionSum} {d : ℕ} :
    d ∈ σ.degSet ↔ ∃ i : Fin σ.s, σ.part i = d := by
  rw [degSet_def, Finset.mem_image]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩⟩

theorem degSet_nonempty (σ : TropPartitionSum) : σ.degSet.Nonempty := by
  rw [degSet_def]
  exact Finset.image_nonempty.mpr ⟨⟨0, σ.hs⟩, Finset.mem_univ _⟩

/-- Multiset of partition exponents `[|λ_1, ..., λ_s|]` of a tropical partition-sum. -/
def partMultiset (σ : TropPartitionSum) : Multiset ℕ :=
  Multiset.ofList (List.ofFn σ.part)

theorem mem_partMultiset_iff {σ : TropPartitionSum} {d : ℕ} :
    d ∈ σ.partMultiset ↔ d ∈ σ.degSet := by
  simp only [partMultiset, Multiset.mem_coe, List.mem_ofFn, mem_degSet_iff]

theorem card_partMultiset (σ : TropPartitionSum) : σ.partMultiset.card = σ.s := by
  simp [partMultiset]

/-- Extensionality for `TropPartitionSum` across a length equality `hs : σ₁.s = σ₂.s`. -/
theorem ext_cast {σ₁ σ₂ : TropPartitionSum} (hs : σ₁.s = σ₂.s)
    (hcoeff : ∀ i : Fin σ₁.s, σ₁.coeff i = σ₂.coeff (i.cast hs))
    (hpart : ∀ i : Fin σ₁.s, σ₁.part i = σ₂.part (i.cast hs)) : σ₁ = σ₂ := by
  cases σ₁
  cases σ₂
  dsimp only at hs hcoeff hpart
  subst hs
  congr 1
  · exact funext fun i ↦ hcoeff i
  · exact funext fun i ↦ hpart i

/-- Finite bend locus `V(σ) ∩ ℝ` of a tropical partition-sum (`L1315`). -/
def bendLocus (σ : TropPartitionSum) : Set ℝ :=
  { x : ℝ | IsBendPoint Finset.univ (σ.termVal (x : WithTop ℝ)) }

/-- Full tropical hypersurface `V(σ) ⊆ 𝕋` including `∞` (`L1315`, `Ex L1330`). -/
def hypersurface (σ : TropPartitionSum) : Set (WithTop ℝ) :=
  { x : WithTop ℝ | IsTropVanishing Finset.univ (σ.termVal x) }

@[simp]
theorem mem_bendLocus_iff {σ : TropPartitionSum} {x : ℝ} :
    x ∈ σ.bendLocus ↔ IsBendPoint Finset.univ (σ.termVal (x : WithTop ℝ)) :=
  Iff.rfl

@[simp]
theorem mem_hypersurface_iff {σ : TropPartitionSum} {x : WithTop ℝ} :
    x ∈ σ.hypersurface ↔ IsTropVanishing Finset.univ (σ.termVal x) :=
  Iff.rfl

theorem top_mem_hypersurface (σ : TropPartitionSum) : (⊤ : WithTop ℝ) ∈ σ.hypersurface := by
  rw [mem_hypersurface_iff, isTropVanishing_iff]
  left
  refine top_unique (Finset.le_inf fun i _ ↦ ?_)
  rw [termVal_top]

theorem coe_mem_hypersurface_iff {σ : TropPartitionSum} {x : ℝ} :
    (x : WithTop ℝ) ∈ σ.hypersurface ↔ x ∈ σ.bendLocus := by
  rw [mem_hypersurface_iff, isTropVanishing_iff, mem_bendLocus_iff]
  have hne : Finset.univ.inf (σ.termVal (x : WithTop ℝ)) ≠ ⊤ := by
    have hle := Finset.inf_le (f := σ.termVal (x : WithTop ℝ)) (Finset.mem_univ ⟨0, σ.hs⟩)
    rw [termVal_coe] at hle
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hle
  simp [hne]

/-- Minimizing exponent index set `S(a)` (`def:set_of_exponents`). -/
noncomputable def minimizingSet (σ : TropPartitionSum) (x : ℝ) : Finset (Fin σ.s) := by
  classical exact Finset.univ.filter fun i ↦ σ.termVal (x : WithTop ℝ) i = σ.eval (x : WithTop ℝ)

/-- Irrelevant term in `σ` (`def:rel_mon`). -/
def IsIrrelevant (σ : TropPartitionSum) (i : Fin σ.s) : Prop :=
  ∀ x : ℝ, (Finset.univ.erase i).inf (σ.termVal (x : WithTop ℝ)) = σ.eval (x : WithTop ℝ)

/-- Extreme example 1 (`Ex L1330`): a single monomial (`s = 1`) has `V(σ) = {∞}`. -/
theorem hypersurface_of_s_eq_one {σ : TropPartitionSum} (hs1 : σ.s = 1) :
    σ.bendLocus = ∅ ∧ σ.hypersurface = {⊤} := by
  have hb : σ.bendLocus = ∅ := by
    ext x; simp only [mem_bendLocus_iff, isBendPoint_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, i, _, j, _, hij, _⟩
    exact hij (Fin.ext (by omega))
  refine ⟨hb, ?_⟩
  ext x
  cases x with
  | top =>
    rw [Set.mem_singleton_iff]
    exact iff_of_true σ.top_mem_hypersurface rfl
  | coe r =>
    rw [coe_mem_hypersurface_iff, hb, Set.mem_empty_iff_false, Set.mem_singleton_iff]
    exact ⟨False.elim, fun h ↦ WithTop.coe_ne_top h⟩

private lemma withTop_min_add_right (a b c : WithTop ℝ) :
    min (a + c) (b + c) = min a b + c := by
  cases a with
  | top => cases b <;> cases c <;> simp
  | coe ra =>
    cases b with
    | top => cases c <;> simp
    | coe rb =>
      cases c with
      | top => simp
      | coe rc =>
        simp only [← WithTop.coe_add, ← WithTop.coe_min]
        congr 1
        rcases le_total ra rb with h | h <;> simp [h]

private lemma finset_inf_add_right {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ)
    (c : WithTop ℝ) : s.inf (fun i ↦ f i + c) = s.inf f + c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, ih]
    exact withTop_min_add_right _ _ _

/-- Extreme example 2 (`Ex L1331-1338`): homogeneous partition (`all λ_i = d`). -/
theorem hypersurface_of_all_part_eq {σ : TropPartitionSum}
    (hpart : ∀ i j : Fin σ.s, σ.part i = σ.part j) :
    (¬ IsBendPoint Finset.univ (fun i ↦ ((σ.coeff i : ℝ) : WithTop ℝ)) →
      σ.bendLocus = ∅ ∧ σ.hypersurface = {⊤}) ∧
    (IsBendPoint Finset.univ (fun i ↦ ((σ.coeff i : ℝ) : WithTop ℝ)) →
      σ.bendLocus = Set.univ ∧ σ.hypersurface = Set.univ) := by
  set d := σ.part ⟨0, σ.hs⟩
  have hpart' : ∀ i : Fin σ.s, σ.part i = d := fun i ↦ hpart i ⟨0, σ.hs⟩
  have hbend_iff : ∀ x : ℝ,
      x ∈ σ.bendLocus ↔ IsBendPoint Finset.univ (fun i ↦ ((σ.coeff i : ℝ) : WithTop ℝ)) := by
    intro x
    let g : Fin σ.s → WithTop ℝ := fun i ↦ ((σ.coeff i : ℝ) : WithTop ℝ)
    let c : WithTop ℝ := (((d : ℝ) * x : ℝ) : WithTop ℝ)
    have hcongr : ∀ i : Fin σ.s, σ.termVal (x : WithTop ℝ) i = g i + c := fun i ↦ by
      rw [termVal_coe, hpart' i, ← WithTop.coe_add]
    have hinf : Finset.univ.inf (σ.termVal (x : WithTop ℝ)) = Finset.univ.inf g + c := by
      rw [Finset.inf_congr rfl fun i _ ↦ hcongr i]
      exact finset_inf_add_right Finset.univ g c
    rw [mem_bendLocus_iff, isBendPoint_iff, isBendPoint_iff, hinf]
    have hne_iff : Finset.univ.inf g + c ≠ ⊤ ↔ Finset.univ.inf g ≠ ⊤ := by
      rw [ne_eq, WithTop.add_eq_top, not_or]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, WithTop.coe_ne_top⟩⟩
    rw [hne_iff]
    constructor <;> rintro ⟨hne, i, hi, j, hj, hij, hfi, hfj⟩
    · refine ⟨hne, i, hi, j, hj, hij, ?_, ?_⟩
      · rw [hcongr i] at hfi; exact WithTop.add_right_cancel WithTop.coe_ne_top hfi
      · rw [hcongr j] at hfj; exact WithTop.add_right_cancel WithTop.coe_ne_top hfj
    · refine ⟨hne, i, hi, j, hj, hij, ?_, ?_⟩
      · rw [hcongr i]; dsimp only [g]; rw [hfi]
      · rw [hcongr j]; dsimp only [g]; rw [hfj]
  constructor
  · intro hnot
    have hb : σ.bendLocus = ∅ := by
      ext x
      rw [hbend_iff x]; exact iff_of_false hnot id
    refine ⟨hb, ?_⟩
    ext x; cases x with
    | top =>
      rw [Set.mem_singleton_iff]
      exact iff_of_true σ.top_mem_hypersurface rfl
    | coe r =>
      rw [coe_mem_hypersurface_iff, hb, Set.mem_empty_iff_false, Set.mem_singleton_iff]
      exact ⟨False.elim, fun h ↦ WithTop.coe_ne_top h⟩
  · intro hmem
    have hb : σ.bendLocus = Set.univ := by
      ext x
      rw [hbend_iff x]; exact iff_of_true hmem trivial
    refine ⟨hb, ?_⟩
    ext x; cases x with
    | top =>
      exact iff_of_true σ.top_mem_hypersurface trivial
    | coe r =>
      rw [coe_mem_hypersurface_iff, hb]
      exact iff_of_true trivial trivial

/-- Coefficient `b_d = min { a_i | λ_i = d }` of the polynomialization `Π(σ)` (`Def L1347`). -/
def polyCoeffInt (σ : TropPartitionSum) (d : ℕ) : ℤ := by
  classical
  exact if h : (Finset.univ.filter fun i ↦ σ.part i = d).Nonempty then
    (Finset.univ.filter fun i ↦ σ.part i = d).inf' h σ.coeff
  else 0

theorem polyCoeffInt_le {σ : TropPartitionSum} {i : Fin σ.s} :
    σ.polyCoeffInt (σ.part i) ≤ σ.coeff i := by
  classical
  have hm : i ∈ Finset.univ.filter (fun j : Fin σ.s ↦ σ.part j = σ.part i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hne : (Finset.univ.filter fun j ↦ σ.part j = σ.part i).Nonempty := ⟨i, hm⟩
  simp only [polyCoeffInt, hne, ↓reduceDIte]
  exact Finset.inf'_le σ.coeff hm

theorem exists_eq_polyCoeffInt {σ : TropPartitionSum} {d : ℕ} (hd : d ∈ σ.degSet) :
    ∃ i : Fin σ.s, σ.part i = d ∧ σ.coeff i = σ.polyCoeffInt d := by
  classical
  obtain ⟨i₀, hi₀⟩ := mem_degSet_iff.mp hd
  have hne : (Finset.univ.filter fun j ↦ σ.part j = d).Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_inf' hne σ.coeff
  rw [Finset.mem_filter] at hi_mem
  refine ⟨i, hi_mem.2, ?_⟩
  simp only [polyCoeffInt, hne, ↓reduceDIte, hi_eq]

/-- Polynomialization term `b_d ⊙ x^d` (`Def L1347`). -/
noncomputable def polyTerm (σ : TropPartitionSum) (x : WithTop ℝ) (d : ℕ) : WithTop ℝ :=
  match x with
  | ⊤ => ⊤
  | (r : ℝ) => (((σ.polyCoeffInt d : ℝ) + (d : ℝ) * r : ℝ) : WithTop ℝ)

theorem polyTerm_top (σ : TropPartitionSum) (d : ℕ) : σ.polyTerm ⊤ d = ⊤ := by
  rfl

theorem polyTerm_coe (σ : TropPartitionSum) (r : ℝ) (d : ℕ) :
    σ.polyTerm (r : WithTop ℝ) d = (((σ.polyCoeffInt d : ℝ) + (d : ℝ) * r : ℝ) : WithTop ℝ) := by
  rfl

/-- Evaluation map `ev_{Π(σ)}` of the polynomialization (`Def L1347`). -/
noncomputable def polyEval (σ : TropPartitionSum) (x : WithTop ℝ) : WithTop ℝ :=
  σ.degSet.inf (σ.polyTerm x)

/-- Finite bend locus `V(Π(σ)) ∩ ℝ` of the polynomialization. -/
def polyBendLocus (σ : TropPartitionSum) : Set ℝ :=
  { x : ℝ | IsBendPoint σ.degSet (σ.polyTerm (x : WithTop ℝ)) }

@[simp]
theorem mem_polyBendLocus_iff {σ : TropPartitionSum} {x : ℝ} :
    x ∈ σ.polyBendLocus ↔ IsBendPoint σ.degSet (σ.polyTerm (x : WithTop ℝ)) :=
  Iff.rfl

/-- Polynomialization preserves the evaluation function: `ev_{Π(σ)}(x) = ev_σ(x)` (`L1371`). -/
theorem polyEval_eq_eval (σ : TropPartitionSum) (x : WithTop ℝ) : σ.polyEval x = σ.eval x := by
  cases x with
  | top =>
    have h1 : σ.polyEval ⊤ = ⊤ := top_unique (Finset.le_inf fun _ _ ↦ by rw [polyTerm_top])
    have h2 : σ.eval ⊤ = ⊤ := top_unique (Finset.le_inf fun _ _ ↦ by rw [termVal_top])
    rw [h1, h2]
  | coe r =>
    apply le_antisymm
    · refine Finset.le_inf fun i _ ↦ ?_
      have hd : σ.part i ∈ σ.degSet := mem_degSet_iff.mpr ⟨i, rfl⟩
      have hle1 : σ.polyEval (r : WithTop ℝ) ≤ σ.polyTerm (r : WithTop ℝ) (σ.part i) :=
        Finset.inf_le hd
      have hle2 : σ.polyTerm (r : WithTop ℝ) (σ.part i) ≤ σ.termVal (r : WithTop ℝ) i := by
        rw [polyTerm_coe, termVal_coe, WithTop.coe_le_coe]
        have hc := σ.polyCoeffInt_le (i := i)
        have hcr : (σ.polyCoeffInt (σ.part i) : ℝ) ≤ (σ.coeff i : ℝ) := Int.cast_le.mpr hc
        linarith
      exact hle1.trans hle2
    · refine Finset.le_inf fun d hd ↦ ?_
      obtain ⟨i, hi_part, hi_coeff⟩ := σ.exists_eq_polyCoeffInt hd
      have hle : σ.eval (r : WithTop ℝ) ≤ σ.termVal (r : WithTop ℝ) i :=
        Finset.inf_le (Finset.mem_univ i)
      have heq : σ.termVal (r : WithTop ℝ) i = σ.polyTerm (r : WithTop ℝ) d := by
        rw [termVal_coe, polyTerm_coe, hi_part, hi_coeff]
      exact heq ▸ hle

theorem polyBendLocus_subset_bendLocus (σ : TropPartitionSum) : σ.polyBendLocus ⊆ σ.bendLocus := by
  intro x hx
  rcases isBendPoint_iff.mp (mem_polyBendLocus_iff.mp hx) with
    ⟨hne, d₁, hd₁, d₂, hd₂, hd12, hfd₁, hfd₂⟩
  change σ.polyTerm (x : WithTop ℝ) d₁ = σ.polyEval (x : WithTop ℝ) at hfd₁
  change σ.polyTerm (x : WithTop ℝ) d₂ = σ.polyEval (x : WithTop ℝ) at hfd₂
  obtain ⟨i₁, hi₁_part, hi₁_coeff⟩ := σ.exists_eq_polyCoeffInt hd₁
  obtain ⟨i₂, hi₂_part, hi₂_coeff⟩ := σ.exists_eq_polyCoeffInt hd₂
  have hij : i₁ ≠ i₂ := fun hEq ↦ hd12 (hi₁_part.symm.trans (hEq ▸ hi₂_part))
  have hev := σ.polyEval_eq_eval (x : WithTop ℝ)
  rw [mem_bendLocus_iff, isBendPoint_iff]
  change σ.eval (x : WithTop ℝ) ≠ ⊤ ∧ _
  refine ⟨hev ▸ hne, i₁, Finset.mem_univ _, i₂, Finset.mem_univ _, hij, ?_, ?_⟩
  · change σ.termVal (x : WithTop ℝ) i₁ = σ.eval (x : WithTop ℝ)
    rw [← hev, ← hfd₁, termVal_coe, polyTerm_coe, hi₁_part, hi₁_coeff]
  · change σ.termVal (x : WithTop ℝ) i₂ = σ.eval (x : WithTop ℝ)
    rw [← hev, ← hfd₂, termVal_coe, polyTerm_coe, hi₂_part, hi₂_coeff]

/-- `V(Π(σ)) ∩ ℝ` is finite (`L1357`, `L1365`). -/
theorem polyBendLocus_finite (σ : TropPartitionSum) : σ.polyBendLocus.Finite := by
  classical
  let pairs := (σ.degSet ×ˢ σ.degSet).filter fun p : ℕ × ℕ ↦ p.1 ≠ p.2
  let intercept : ℕ × ℕ → ℝ := fun p ↦
    ((σ.polyCoeffInt p.2 : ℝ) - (σ.polyCoeffInt p.1 : ℝ)) / ((p.1 : ℝ) - (p.2 : ℝ))
  refine ((Finset.finite_toSet pairs).image intercept).subset fun x hx ↦ ?_
  rcases isBendPoint_iff.mp (mem_polyBendLocus_iff.mp hx) with
    ⟨_, d₁, hd₁, d₂, hd₂, hd12, hfd₁, hfd₂⟩
  have heq : σ.polyTerm (x : WithTop ℝ) d₁ = σ.polyTerm (x : WithTop ℝ) d₂ := hfd₁.trans hfd₂.symm
  rw [polyTerm_coe, polyTerm_coe, WithTop.coe_eq_coe] at heq
  have hsub_ne : (d₁ : ℝ) - (d₂ : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd12)
  have hx_eq : intercept (d₁, d₂) = x := by
    simp only [intercept]
    rw [div_eq_iff hsub_ne]
    linarith
  exact ⟨(d₁, d₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hd₁, hd₂⟩, hd12⟩, hx_eq⟩

/-- A tropical partition-sum `σ` is of polynomial type if `V(σ) = V(Π(σ))` (`Def L1356`). -/
def IsOfPolynomialType (σ : TropPartitionSum) : Prop :=
  σ.bendLocus = σ.polyBendLocus

theorem isOfPolynomialType_iff (σ : TropPartitionSum) :
    σ.IsOfPolynomialType ↔ σ.bendLocus = σ.polyBendLocus :=
  Iff.rfl

/-- Polynomial-type equivalence `V(σ) = V(Π(σ)) ↔ V(σ).Finite` (`Def L1356-1358`). -/
theorem isOfPolynomialType_iff_finite (σ : TropPartitionSum) :
    σ.IsOfPolynomialType ↔ σ.bendLocus.Finite := by
  rw [isOfPolynomialType_iff]
  constructor
  · intro heq; rw [heq]; exact σ.polyBendLocus_finite
  · intro hfin
    refine Set.Subset.antisymm ?_ σ.polyBendLocus_subset_bendLocus
    intro x hx
    by_contra hnot
    rcases isBendPoint_iff.mp (mem_bendLocus_iff.mp hx) with
      ⟨_, i₁, _, i₂, _, hij, hfi₁, hfi₂⟩
    have hev := σ.polyEval_eq_eval (x : WithTop ℝ)
    have hpoly_le₁ : σ.polyEval (x : WithTop ℝ) ≤ σ.polyTerm (x : WithTop ℝ) (σ.part i₁) :=
      Finset.inf_le (mem_degSet_iff.mpr ⟨i₁, rfl⟩)
    have hterm_ge₁ : σ.polyTerm (x : WithTop ℝ) (σ.part i₁) ≤ σ.termVal (x : WithTop ℝ) i₁ := by
      rw [polyTerm_coe, termVal_coe, WithTop.coe_le_coe]
      have := Int.cast_le (R := ℝ).mpr (σ.polyCoeffInt_le (i := i₁))
      linarith
    have hterm_eq₁ : σ.polyTerm (x : WithTop ℝ) (σ.part i₁) = σ.polyEval (x : WithTop ℝ) :=
      le_antisymm (hterm_ge₁.trans (hfi₁.trans hev.symm).le) hpoly_le₁
    have hpoly_le₂ : σ.polyEval (x : WithTop ℝ) ≤ σ.polyTerm (x : WithTop ℝ) (σ.part i₂) :=
      Finset.inf_le (mem_degSet_iff.mpr ⟨i₂, rfl⟩)
    have hterm_ge₂ : σ.polyTerm (x : WithTop ℝ) (σ.part i₂) ≤ σ.termVal (x : WithTop ℝ) i₂ := by
      rw [polyTerm_coe, termVal_coe, WithTop.coe_le_coe]
      have := Int.cast_le (R := ℝ).mpr (σ.polyCoeffInt_le (i := i₂))
      linarith
    have hterm_eq₂ : σ.polyTerm (x : WithTop ℝ) (σ.part i₂) = σ.polyEval (x : WithTop ℝ) :=
      le_antisymm (hterm_ge₂.trans (hfi₂.trans hev.symm).le) hpoly_le₂
    have hd_eq : σ.part i₁ = σ.part i₂ := by
      by_contra hne
      have hne_top : σ.polyEval (x : WithTop ℝ) ≠ ⊤ := by
        rw [← hterm_eq₁, polyTerm_coe]; exact WithTop.coe_ne_top
      exact hnot (mem_polyBendLocus_iff.mpr (isBendPoint_iff.mpr
        ⟨hne_top, σ.part i₁, mem_degSet_iff.mpr ⟨i₁, rfl⟩,
          σ.part i₂, mem_degSet_iff.mpr ⟨i₂, rfl⟩, hne, hterm_eq₁, hterm_eq₂⟩))
    set d₀ := σ.part i₁
    have hc₁ : σ.coeff i₁ = σ.polyCoeffInt d₀ := by
      rw [← σ.eval_def] at hfi₁
      have heq' : σ.termVal (x : WithTop ℝ) i₁ = σ.polyTerm (x : WithTop ℝ) d₀ := by
        rw [hfi₁, ← hev, hterm_eq₁]
      rw [termVal_coe, polyTerm_coe, WithTop.coe_eq_coe] at heq'
      have hcr : (σ.coeff i₁ : ℝ) = (σ.polyCoeffInt d₀ : ℝ) := by linarith
      exact Int.cast_injective hcr
    have hc₂ : σ.coeff i₂ = σ.polyCoeffInt d₀ := by
      rw [← σ.eval_def] at hfi₂
      have heq' : σ.termVal (x : WithTop ℝ) i₂ = σ.polyTerm (x : WithTop ℝ) d₀ := by
        rw [hfi₂, ← hev, hterm_eq₁]
      rw [termVal_coe, polyTerm_coe, ← hd_eq, WithTop.coe_eq_coe] at heq'
      have hcr : (σ.coeff i₂ : ℝ) = (σ.polyCoeffInt d₀ : ℝ) := by linarith
      exact Int.cast_injective hcr
    have hstrict : ∀ d ∈ σ.degSet, d ≠ d₀ →
        σ.polyTerm (x : WithTop ℝ) d₀ < σ.polyTerm (x : WithTop ℝ) d := by
      intro d hd hdd₀
      have hle : σ.polyTerm (x : WithTop ℝ) d₀ ≤ σ.polyTerm (x : WithTop ℝ) d := by
        rw [hterm_eq₁]; exact Finset.inf_le hd
      refine lt_of_le_of_ne hle fun heq' ↦ hnot (mem_polyBendLocus_iff.mpr (isBendPoint_iff.mpr
        ⟨?_, d₀, mem_degSet_iff.mpr ⟨i₁, rfl⟩, d, hd, hdd₀.symm, hterm_eq₁,
          heq'.symm.trans hterm_eq₁⟩))
      change σ.polyEval (x : WithTop ℝ) ≠ ⊤
      rw [← hterm_eq₁, polyTerm_coe]; exact WithTop.coe_ne_top
    classical
    let others := σ.degSet.erase d₀
    let gap : ℕ → ℝ := fun d ↦
      (((σ.polyCoeffInt d : ℝ) + (d : ℝ) * x) - ((σ.polyCoeffInt d₀ : ℝ) + (d₀ : ℝ) * x)) /
        (|(d : ℝ) - (d₀ : ℝ)| + 1)
    have hgap_pos : ∀ d ∈ others, 0 < gap d := by
      intro d hd
      rw [Finset.mem_erase] at hd
      have hlt := hstrict d hd.2 hd.1
      rw [polyTerm_coe, polyTerm_coe, WithTop.coe_lt_coe] at hlt
      exact div_pos (sub_pos.mpr hlt) (by positivity)
    let δ : ℝ := if h : others.Nonempty then (others.image gap).min' (Finset.image_nonempty.mpr h)
      else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]
      split_ifs with hne
      · rw [Finset.lt_min'_iff]
        intro y hy
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
        exact hgap_pos d hd
      · exact zero_lt_one
    have hIoo_sub : Set.Ioo (x - δ) (x + δ) ⊆ σ.bendLocus := by
      intro y hy
      have hy_dist : |y - x| < δ := abs_sub_lt_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hdom : ∀ d ∈ σ.degSet, σ.polyTerm (y : WithTop ℝ) d₀ ≤ σ.polyTerm (y : WithTop ℝ) d := by
        intro d hd
        by_cases hdd₀ : d = d₀
        · subst hdd₀; exact le_rfl
        · have hd_o : d ∈ others := Finset.mem_erase.mpr ⟨hdd₀, hd⟩
          have hne_o : others.Nonempty := ⟨d, hd_o⟩
          have hδ_le : δ ≤ gap d := by
            dsimp only [δ]
            simp only [hne_o, ↓reduceDIte]
            exact Finset.min'_le _ _ (Finset.mem_image_of_mem gap hd_o)
          have hy_lt_gap : |y - x| < gap d := hy_dist.trans_le hδ_le
          have hpos_den : 0 < |(d : ℝ) - (d₀ : ℝ)| + 1 := by positivity
          have hmul : |y - x| * (|(d : ℝ) - (d₀ : ℝ)| + 1) <
              ((σ.polyCoeffInt d : ℝ) + (d : ℝ) * x) -
                ((σ.polyCoeffInt d₀ : ℝ) + (d₀ : ℝ) * x) :=
            (lt_div_iff₀ hpos_den).mp hy_lt_gap
          have habs : ((d₀ : ℝ) - (d : ℝ)) * (y - x) ≤ |y - x| * |(d : ℝ) - (d₀ : ℝ)| := by
            calc ((d₀ : ℝ) - (d : ℝ)) * (y - x)
                ≤ |((d₀ : ℝ) - (d : ℝ)) * (y - x)| := le_abs_self _
              _ = |(d₀ : ℝ) - (d : ℝ)| * |y - x| := abs_mul _ _
              _ = |y - x| * |(d : ℝ) - (d₀ : ℝ)| := by
                rw [mul_comm, abs_sub_comm (d₀ : ℝ) (d : ℝ)]
          have hle_part : |y - x| * |(d : ℝ) - (d₀ : ℝ)| ≤
              |y - x| * (|(d : ℝ) - (d₀ : ℝ)| + 1) := by
            gcongr; linarith
          rw [polyTerm_coe, polyTerm_coe, WithTop.coe_le_coe]
          linarith
      have hinf_y : σ.eval (y : WithTop ℝ) = σ.polyTerm (y : WithTop ℝ) d₀ := by
        rw [← σ.polyEval_eq_eval]
        exact le_antisymm (Finset.inf_le (mem_degSet_iff.mpr ⟨i₁, rfl⟩)) (Finset.le_inf hdom)
      have hne_y : σ.eval (y : WithTop ℝ) ≠ ⊤ := by
        rw [hinf_y, polyTerm_coe]; exact WithTop.coe_ne_top
      rw [mem_bendLocus_iff, isBendPoint_iff]
      refine ⟨hne_y, i₁, Finset.mem_univ _, i₂, Finset.mem_univ _, hij, ?_, ?_⟩
      · change σ.termVal (y : WithTop ℝ) i₁ = σ.eval (y : WithTop ℝ)
        rw [hinf_y, termVal_coe, polyTerm_coe, hc₁]
      · change σ.termVal (y : WithTop ℝ) i₂ = σ.eval (y : WithTop ℝ)
        rw [hinf_y, termVal_coe, polyTerm_coe, hd_eq.symm, hc₂]
    exact (Set.Ioo_infinite (by linarith : x - δ < x + δ)).mono hIoo_sub hfin

/-- Tropical vanishing of the degree-`d` coefficient sum `b_d = ⨁_{λ_i = d} a_i`. -/
def degSliceVanishes (σ : TropPartitionSum) (d : ℕ) : Prop :=
  IsBendPoint (Finset.univ.filter fun i : Fin σ.s ↦ σ.part i = d)
    fun i ↦ ((σ.coeff i : ℝ) : WithTop ℝ)

/-- Sufficient criterion (`Prop L1361`): if no degree slice `⨁_{λ_i = d} a_i` vanishes
tropically, then `V(σ) = V(Π(σ))` (hence `V(σ).Finite`). -/
theorem isOfPolynomialType_of_forall_not_degSliceVanishes {σ : TropPartitionSum}
    (hno : ∀ d ∈ σ.degSet, ¬ σ.degSliceVanishes d) :
    σ.IsOfPolynomialType ∧ σ.bendLocus.Finite := by
  suffices h : σ.IsOfPolynomialType by
    exact ⟨h, (σ.isOfPolynomialType_iff_finite).mp h⟩
  rw [isOfPolynomialType_iff]
  refine Set.Subset.antisymm ?_ σ.polyBendLocus_subset_bendLocus
  intro x hx
  by_contra hnot
  rcases isBendPoint_iff.mp (mem_bendLocus_iff.mp hx) with
    ⟨_, i₁, _, i₂, _, hij, hfi₁, hfi₂⟩
  rw [← σ.eval_def] at hfi₁ hfi₂
  have hev := σ.polyEval_eq_eval (x : WithTop ℝ)
  have hterm_eq₁ : σ.polyTerm (x : WithTop ℝ) (σ.part i₁) = σ.polyEval (x : WithTop ℝ) := by
    refine le_antisymm ?_ (Finset.inf_le (mem_degSet_iff.mpr ⟨i₁, rfl⟩))
    rw [hev, ← hfi₁, polyTerm_coe, termVal_coe, WithTop.coe_le_coe]
    have := Int.cast_le (R := ℝ).mpr (σ.polyCoeffInt_le (i := i₁))
    linarith
  have hterm_eq₂ : σ.polyTerm (x : WithTop ℝ) (σ.part i₂) = σ.polyEval (x : WithTop ℝ) := by
    refine le_antisymm ?_ (Finset.inf_le (mem_degSet_iff.mpr ⟨i₂, rfl⟩))
    rw [hev, ← hfi₂, polyTerm_coe, termVal_coe, WithTop.coe_le_coe]
    have := Int.cast_le (R := ℝ).mpr (σ.polyCoeffInt_le (i := i₂))
    linarith
  have hd_eq : σ.part i₁ = σ.part i₂ := by
    by_contra hne
    have hne_top : σ.polyEval (x : WithTop ℝ) ≠ ⊤ := by
      rw [← hterm_eq₁, polyTerm_coe]; exact WithTop.coe_ne_top
    exact hnot (mem_polyBendLocus_iff.mpr (isBendPoint_iff.mpr
      ⟨hne_top, σ.part i₁, mem_degSet_iff.mpr ⟨i₁, rfl⟩,
        σ.part i₂, mem_degSet_iff.mpr ⟨i₂, rfl⟩, hne, hterm_eq₁, hterm_eq₂⟩))
  set d₀ := σ.part i₁
  have hc₁ : σ.coeff i₁ = σ.polyCoeffInt d₀ := by
    have heq' : σ.termVal (x : WithTop ℝ) i₁ = σ.polyTerm (x : WithTop ℝ) d₀ := by
      rw [hfi₁, ← hev, hterm_eq₁]
    rw [termVal_coe, polyTerm_coe, WithTop.coe_eq_coe] at heq'
    exact Int.cast_injective (by linarith : (σ.coeff i₁ : ℝ) = (σ.polyCoeffInt d₀ : ℝ))
  have hc₂ : σ.coeff i₂ = σ.polyCoeffInt d₀ := by
    have heq' : σ.termVal (x : WithTop ℝ) i₂ = σ.polyTerm (x : WithTop ℝ) d₀ := by
      rw [hfi₂, ← hev, hterm_eq₁]
    rw [termVal_coe, polyTerm_coe, ← hd_eq, WithTop.coe_eq_coe] at heq'
    exact Int.cast_injective (by linarith : (σ.coeff i₂ : ℝ) = (σ.polyCoeffInt d₀ : ℝ))
  apply hno d₀ (mem_degSet_iff.mpr ⟨i₁, rfl⟩)
  classical
  set filt := Finset.univ.filter fun i : Fin σ.s ↦ σ.part i = d₀
  have hi₁_f : i₁ ∈ filt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hi₂_f : i₂ ∈ filt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_eq.symm⟩
  have hinf_d₀ : filt.inf (fun i ↦ ((σ.coeff i : ℝ) : WithTop ℝ)) =
      ((σ.polyCoeffInt d₀ : ℝ) : WithTop ℝ) := by
    apply le_antisymm
    · calc filt.inf (fun i ↦ ((σ.coeff i : ℝ) : WithTop ℝ))
          ≤ ((σ.coeff i₁ : ℝ) : WithTop ℝ) := Finset.inf_le hi₁_f
        _ = ((σ.polyCoeffInt d₀ : ℝ) : WithTop ℝ) := by rw [hc₁]
    · refine Finset.le_inf fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      rw [WithTop.coe_le_coe, Int.cast_le, ← hi.2]
      exact σ.polyCoeffInt_le
  rw [degSliceVanishes, isBendPoint_iff]
  refine ⟨by rw [hinf_d₀]; exact WithTop.coe_ne_top, i₁, hi₁_f, i₂, hi₂_f, hij, ?_, ?_⟩
  · rw [hinf_d₀, hc₁]
  · rw [hinf_d₀, hc₂]

/-- Extreme example 3 (`Ex L1339-1340`): all exponents distinct implies `V(σ)` finite. -/
theorem bendLocus_finite_of_strictAnti {σ : TropPartitionSum} (hanti : StrictAnti σ.part) :
    σ.bendLocus.Finite := by
  refine (isOfPolynomialType_of_forall_not_degSliceVanishes fun d _ hvan ↦ ?_).2
  rcases isBendPoint_iff.mp hvan with ⟨_, i₁, hi₁, i₂, hi₂, hij, _⟩
  rw [Finset.mem_filter] at hi₁ hi₂
  exact hij (hanti.injective (hi₁.2.trans hi₂.2.symm))

end TropPartitionSum

end PartitionSums

/-! ### 3. Repaired `Ω(S)` and Hahn `[k - 1]^c` finiteness -/

section OmegaLocus

/-- Repaired `Ω(S) = ⋃_{d ∈ deg(S)} V(Δ_{S_d, ∅}|_{w=0})` (union replacing `⋂` at
`GLV.tex:1378`). -/
noncomputable def omegaLocus (S : SupportSet) : Set (S.monomials → ℤ) :=
  ⋃ d ∈ S.degSet,
    { P | IsBendPoint (S.degSlice d).attach fun M ↦
      ((P ⟨M.1, S.degSlice_subset d M.2⟩ + kWeight S.k M.1 : ℝ) : WithTop ℝ) }

@[simp]
theorem mem_omegaLocus_iff {S : SupportSet} {P : S.monomials → ℤ} :
    P ∈ omegaLocus S ↔
      ∃ d ∈ S.degSet, IsBendPoint (S.degSlice d).attach fun M ↦
        ((P ⟨M.1, S.degSlice_subset d M.2⟩ + kWeight S.k M.1 : ℝ) : WithTop ℝ) := by
  simp only [omegaLocus, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

private noncomputable def supportSortList (S : SupportSet) : List S.monomials :=
  S.monomials.attach.toList.mergeSort
    (fun M₁ M₂ : S.monomials ↦ decide (diffDeg M₂.1 ≤ diffDeg M₁.1))

private lemma supportSortList_perm (S : SupportSet) :
    (supportSortList S).Perm S.monomials.attach.toList :=
  List.mergeSort_perm _ _

private lemma supportSortList_length_pos (S : SupportSet) : 0 < (supportSortList S).length := by
  rw [supportSortList, List.length_mergeSort, Finset.length_toList, Finset.card_attach]
  exact S.nonempty.card_pos

/-- Package `(S, P)` as a `TropPartitionSum` sorting monomials by descending degree. -/
noncomputable def supportPartitionSum (S : SupportSet) (P : S.monomials → ℤ) :
    TropPartitionSum where
  s := (supportSortList S).length
  hs := supportSortList_length_pos S
  coeff i :=
    let M := (supportSortList S)[i.1]'i.2
    P M + kWeight S.k M.1
  part i := diffDeg ((supportSortList S)[i.1]'i.2).1
  part_pos i := by
    let M := (supportSortList S)[i.1]'i.2
    have hM0 : M.1 ≠ 0 := fun h0 ↦ S.zero_notMem (h0 ▸ M.2)
    exact diffDeg_pos_iff.mpr hM0
  part_antitone := by
    let r : S.monomials → S.monomials → Bool :=
      fun M₁ M₂ ↦ decide (diffDeg M₂.1 ≤ diffDeg M₁.1)
    have htrans : ∀ a b c : S.monomials, r a b = true → r b c = true → r a c = true := by
      intro a b c hab hbc; simp only [r, decide_eq_true_eq] at hab hbc ⊢; omega
    have htot : ∀ a b : S.monomials, (r a b || r b a) = true := by
      intro a b; simp only [r, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
    have hp := List.pairwise_mergeSort htrans htot S.monomials.attach.toList
    rw [List.pairwise_iff_getElem] at hp
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hp_ij := hp i.1 j.1 i.2 j.2 hlt
      simp only [supportSortList, r, decide_eq_true_eq] at hp_ij
      exact hp_ij

private lemma supportPartitionSum_s (S : SupportSet) (P : S.monomials → ℤ) :
    (supportPartitionSum S P).s = (supportSortList S).length :=
  rfl

private lemma supportPartitionSum_coeff (S : SupportSet) (P : S.monomials → ℤ)
    (i : Fin (supportPartitionSum S P).s) :
    (supportPartitionSum S P).coeff i =
      P ((supportSortList S)[i.1]'i.2) + kWeight S.k ((supportSortList S)[i.1]'i.2).1 :=
  rfl

private lemma supportPartitionSum_part (S : SupportSet) (P : S.monomials → ℤ)
    (i : Fin (supportPartitionSum S P).s) :
    (supportPartitionSum S P).part i = diffDeg ((supportSortList S)[i.1]'i.2).1 :=
  rfl

private noncomputable def supportSortListEquiv (S : SupportSet) :
    Fin (supportSortList S).length ≃ S.monomials :=
  Equiv.ofBijective (fun i ↦ (supportSortList S)[i.1]'i.2)
    ⟨by
      have hnodup : (supportSortList S).Nodup :=
        (supportSortList_perm S).nodup_iff.mpr S.monomials.attach.nodup_toList
      intro i j hij
      exact List.nodup_iff_injective_getElem.mp hnodup hij,
     by
      intro M
      have hM : M ∈ supportSortList S :=
        (supportSortList_perm S).mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_attach _ M))
      obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hM
      exact ⟨⟨i, hi⟩, hEq⟩⟩

private lemma supportPartitionSum_termVal_coe (S : SupportSet) (P : S.monomials → ℤ) (w : ℝ)
    (i : Fin (supportPartitionSum S P).s) :
    (supportPartitionSum S P).termVal (w : WithTop ℝ) i =
      realDeltaW S P w (supportSortListEquiv S (i.cast (supportPartitionSum_s S P))) := by
  rw [TropPartitionSum.termVal_coe, realDeltaW_apply, ← WithTop.coe_add]
  congr 1
  let j : Fin (supportSortList S).length := i.cast (supportPartitionSum_s S P)
  change ((P ((supportSortList S)[j.1]'j.2) + kWeight S.k ((supportSortList S)[j.1]'j.2).1 : ℤ) :
      ℝ) + (diffDeg ((supportSortList S)[j.1]'j.2).1 : ℝ) * w =
    (P ((supportSortList S)[j.1]'j.2) : ℝ) +
      ((kWeight S.k ((supportSortList S)[j.1]'j.2).1 : ℝ) +
        (diffDeg ((supportSortList S)[j.1]'j.2).1 : ℝ) * w)
  push_cast
  ring

/-- Real-variable evaluation of `supportPartitionSum S P` agrees with the finite infimum of
`realDeltaW S P w`. -/
theorem supportPartitionSum_eval_coe (S : SupportSet) (P : S.monomials → ℤ) (w : ℝ) :
    (supportPartitionSum S P).eval (w : WithTop ℝ) =
      S.monomials.attach.inf (realDeltaW S P w) := by
  rw [TropPartitionSum.eval_def]
  apply le_antisymm
  · refine Finset.le_inf fun M _ ↦ ?_
    let i : Fin (supportPartitionSum S P).s :=
      ((supportSortListEquiv S).symm M).cast (supportPartitionSum_s S P).symm
    have hterm : (supportPartitionSum S P).termVal (w : WithTop ℝ) i = realDeltaW S P w M := by
      rw [supportPartitionSum_termVal_coe]
      simp [i]
    rw [← hterm]
    exact Finset.inf_le (Finset.mem_univ i)
  · refine Finset.le_inf fun i _ ↦ ?_
    rw [supportPartitionSum_termVal_coe]
    exact Finset.inf_le (Finset.mem_attach _ (supportSortListEquiv S
      (i.cast (supportPartitionSum_s S P))))

/-- The bend locus of `supportPartitionSum S P` coincides with the bend locus of
`realDeltaW S P`. -/
theorem supportPartitionSum_bendLocus (S : SupportSet) (P : S.monomials → ℤ) :
    (supportPartitionSum S P).bendLocus =
      { w : ℝ | IsBendPoint S.monomials.attach (realDeltaW S P w) } := by
  ext w
  rw [TropPartitionSum.mem_bendLocus_iff, Set.mem_ofPred_eq, isBendPoint_iff, isBendPoint_iff]
  have hinf : Finset.univ.inf ((supportPartitionSum S P).termVal (w : WithTop ℝ)) =
      S.monomials.attach.inf (realDeltaW S P w) :=
    supportPartitionSum_eval_coe S P w
  rw [hinf]
  constructor
  · rintro ⟨hne, i₁, _, i₂, _, hij, hi₁, hi₂⟩
    let j₁ : Fin (supportSortList S).length := i₁.cast (supportPartitionSum_s S P)
    let j₂ : Fin (supportSortList S).length := i₂.cast (supportPartitionSum_s S P)
    have hj12 : j₁ ≠ j₂ := fun hEq ↦ hij (Fin.ext (congrArg Fin.val hEq))
    refine ⟨hne, supportSortListEquiv S j₁, Finset.mem_attach _ _,
      supportSortListEquiv S j₂, Finset.mem_attach _ _,
      (supportSortListEquiv S).injective.ne hj12, ?_, ?_⟩
    · rwa [← supportPartitionSum_termVal_coe S P w i₁]
    · rwa [← supportPartitionSum_termVal_coe S P w i₂]
  · rintro ⟨hne, M₁, _, M₂, _, hM12, hM₁, hM₂⟩
    let i₁ : Fin (supportPartitionSum S P).s :=
      ((supportSortListEquiv S).symm M₁).cast (supportPartitionSum_s S P).symm
    let i₂ : Fin (supportPartitionSum S P).s :=
      ((supportSortListEquiv S).symm M₂).cast (supportPartitionSum_s S P).symm
    have hi12 : i₁ ≠ i₂ := fun hEq ↦
      (supportSortListEquiv S).symm.injective.ne hM12 (Fin.ext (congrArg Fin.val hEq))
    refine ⟨hne, i₁, Finset.mem_univ _, i₂, Finset.mem_univ _, hi12, ?_, ?_⟩
    · rw [supportPartitionSum_termVal_coe S P w i₁]; simpa [i₁] using hM₁
    · rw [supportPartitionSum_termVal_coe S P w i₂]; simpa [i₂] using hM₂

/-- The exponent multiset of `supportPartitionSum S P` equals `degMultiset S`. -/
theorem partMultiset_supportPartitionSum (S : SupportSet) (P : S.monomials → ℤ) :
    (supportPartitionSum S P).partMultiset = degMultiset S := by
  rw [TropPartitionSum.partMultiset, degMultiset]
  have hlist : List.ofFn (supportPartitionSum S P).part =
      (supportSortList S).map fun M : S.monomials ↦ diffDeg M.1 := by
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, supportPartitionSum_s])
      fun i hi₁ hi₂ ↦ ?_
    rw [List.getElem_ofFn, List.getElem_map, supportPartitionSum_part]
    rfl
  rw [hlist]
  have hperm : ((supportSortList S).map fun M : S.monomials ↦ diffDeg M.1).Perm
      (S.monomials.attach.toList.map fun M : S.monomials ↦ diffDeg M.1) :=
    (supportSortList_perm S).map _
  rw [Multiset.coe_eq_coe.mpr hperm]
  change Multiset.map (fun M : S.monomials ↦ diffDeg M.1)
      (Multiset.ofList S.monomials.attach.toList) = S.monomials.val.map diffDeg
  rw [Finset.coe_toList]
  exact Multiset.attach_map_val' S.monomials.val diffDeg

private lemma list_ofFn_part_eq_of_partMultiset_eq {σ₁ σ₂ : TropPartitionSum}
    (h : σ₁.partMultiset = σ₂.partMultiset) :
    List.ofFn σ₁.part = List.ofFn σ₂.part := by
  have hperm : (List.ofFn σ₁.part).Perm (List.ofFn σ₂.part) :=
    Multiset.coe_eq_coe.mp h
  have hpair : ∀ σ : TropPartitionSum, (List.ofFn σ.part).Pairwise (· ≥ ·) := by
    intro σ
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_ofFn] at hi hj
    simp only [List.getElem_ofFn]
    exact σ.part_antitone (Fin.mk_le_mk.mpr (Nat.le_of_lt hij))
  exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ le_antisymm hba hab) (hpair σ₁) (hpair σ₂)

private lemma s_eq_supportSortList_length {S : SupportSet} {σ : TropPartitionSum}
    (hσ : σ.partMultiset = degMultiset S) :
    σ.s = (supportSortList S).length := by
  rw [← σ.card_partMultiset, hσ, ← partMultiset_supportPartitionSum S (fun _ ↦ 0),
    TropPartitionSum.card_partMultiset, supportPartitionSum_s]

private noncomputable def supportPartitionSumInv (S : SupportSet)
    (σ : { σ : TropPartitionSum // σ.partMultiset = degMultiset S }) (M : S.monomials) : ℤ :=
  σ.1.coeff (((supportSortListEquiv S).symm M).cast (s_eq_supportSortList_length σ.2).symm) -
    kWeight S.k M.1

/-- Explicit bijection
`Δ_S|_-(w) : ℤ_S ≃ { σ : TropPartitionSum // σ.partMultiset = degMultiset S }`
(`Prop L1280-1302`, `GLV.tex:1294-1302`). -/
noncomputable def supportPartitionSumEquiv (S : SupportSet) :
    (S.monomials → ℤ) ≃ { σ : TropPartitionSum // σ.partMultiset = degMultiset S } where
  toFun P := ⟨supportPartitionSum S P, partMultiset_supportPartitionSum S P⟩
  invFun := supportPartitionSumInv S
  left_inv P := by
    funext M
    unfold supportPartitionSumInv
    dsimp only
    let j : Fin (supportSortList S).length := (supportSortListEquiv S).symm M
    have hEq : (supportSortList S)[j.1]'j.2 = M :=
      (supportSortListEquiv S).apply_symm_apply M
    change (P ((supportSortList S)[j.1]'j.2) + kWeight S.k ((supportSortList S)[j.1]'j.2).1) -
      kWeight S.k M.1 = P M
    rw [hEq, add_sub_cancel_right]
  right_inv := fun ⟨σ, hσ⟩ ↦ by
    have hσ0 : σ.partMultiset = (supportPartitionSum S (fun _ ↦ 0)).partMultiset :=
      hσ.trans (partMultiset_supportPartitionSum S (fun _ ↦ 0)).symm
    have hlist : List.ofFn σ.part = List.ofFn (supportPartitionSum S (fun _ ↦ 0)).part :=
      list_ofFn_part_eq_of_partMultiset_eq hσ0
    have hs : σ.s = (supportSortList S).length := s_eq_supportSortList_length hσ
    apply Subtype.ext
    refine TropPartitionSum.ext_cast hs.symm ?_ ?_
    · intro i
      let j : Fin (supportSortList S).length := ⟨i.1, (supportPartitionSum_s S _) ▸ i.2⟩
      have hcoeff : (supportPartitionSum S (supportPartitionSumInv S ⟨σ, hσ⟩)).coeff i =
          supportPartitionSumInv S ⟨σ, hσ⟩ (supportSortListEquiv S j) +
            kWeight S.k (supportSortListEquiv S j).1 := rfl
      rw [hcoeff, supportPartitionSumInv]
      dsimp only
      rw [Equiv.symm_apply_apply, sub_add_cancel]
      exact congrArg σ.coeff (Fin.ext rfl)
    · intro i
      have hi0 : i.1 < (supportPartitionSum S (fun _ ↦ 0)).s := i.2
      have hi1 : i.1 < (List.ofFn σ.part).length := by
        rw [List.length_ofFn, hs]; exact i.2
      have hi2 : i.1 < (List.ofFn (supportPartitionSum S (fun _ ↦ 0)).part).length := by
        rw [List.length_ofFn]; exact hi0
      have hget : (List.ofFn σ.part)[i.1]'hi1 =
          (List.ofFn (supportPartitionSum S (fun _ ↦ 0)).part)[i.1]'hi2 := by
        simp only [hlist]
      rw [List.getElem_ofFn, List.getElem_ofFn] at hget
      have hlhs : (supportPartitionSum S (supportPartitionSumInv S ⟨σ, hσ⟩)).part i =
          (supportPartitionSum S (fun _ ↦ 0)).part ⟨i.1, hi0⟩ := rfl
      rw [hlhs, ← hget]
      exact congrArg σ.part (Fin.ext rfl)

/-- Underlying `TropPartitionSum` of `supportPartitionSumEquiv S P`. -/
theorem coe_supportPartitionSumEquiv (S : SupportSet) (P : S.monomials → ℤ) :
    ((supportPartitionSumEquiv S P :
        { σ : TropPartitionSum // σ.partMultiset = degMultiset S }) : TropPartitionSum) =
      supportPartitionSum S P := by
  rfl

/-- `Prop L1280-1287` (formal-expression image): the image of `supportPartitionSum S` consists
precisely of all tropical partition-sums whose exponent multiset equals `degMultiset S`. -/
theorem range_supportPartitionSum_eq (S : SupportSet) :
    Set.range (supportPartitionSum S) =
      { σ : TropPartitionSum | σ.partMultiset = degMultiset S } := by
  ext σ
  constructor
  · rintro ⟨P, rfl⟩
    exact partMultiset_supportPartitionSum S P
  · intro hσ
    refine ⟨(supportPartitionSumEquiv S).symm ⟨σ, hσ⟩, ?_⟩
    rw [← coe_supportPartitionSumEquiv, Equiv.apply_symm_apply]

/-- `Prop L1280-1287`: the family `{ Δ_S|_P(w) | P ∈ ℤ_S }` of tropical partition-sums depends
only on the degree multiset `degMultiset S`. -/
theorem range_supportPartitionSum_eq_of_degMultiset_eq {S₁ S₂ : SupportSet}
    (hdeg : degMultiset S₁ = degMultiset S₂) :
    Set.range (supportPartitionSum S₁) = Set.range (supportPartitionSum S₂) := by
  rw [range_supportPartitionSum_eq, range_supportPartitionSum_eq, hdeg]

/-- `Prop L1280-1287` (evaluation-function form): the family of real-variable tropical evaluation
functions `w ↦ min_{M ∈ S} Δ_S|_P(w)` depends only on `degMultiset S`. -/
theorem range_inf_realDeltaW_eq_of_degMultiset_eq {S₁ S₂ : SupportSet}
    (hdeg : degMultiset S₁ = degMultiset S₂) :
    Set.range (fun P : S₁.monomials → ℤ ↦ fun w : ℝ ↦ S₁.monomials.attach.inf (realDeltaW S₁ P w)) =
      Set.range (fun P : S₂.monomials → ℤ ↦
        fun w : ℝ ↦ S₂.monomials.attach.inf (realDeltaW S₂ P w)) := by
  have h1 : (fun P : S₁.monomials → ℤ ↦ fun w : ℝ ↦ S₁.monomials.attach.inf (realDeltaW S₁ P w)) =
      (fun σ : TropPartitionSum ↦ fun w : ℝ ↦ σ.eval (w : WithTop ℝ)) ∘ supportPartitionSum S₁ := by
    funext P w
    exact (supportPartitionSum_eval_coe S₁ P w).symm
  have h2 : (fun P : S₂.monomials → ℤ ↦ fun w : ℝ ↦ S₂.monomials.attach.inf (realDeltaW S₂ P w)) =
      (fun σ : TropPartitionSum ↦ fun w : ℝ ↦ σ.eval (w : WithTop ℝ)) ∘ supportPartitionSum S₂ := by
    funext P w
    exact (supportPartitionSum_eval_coe S₂ P w).symm
  rw [h1, h2, Set.range_comp, Set.range_comp, range_supportPartitionSum_eq_of_degMultiset_eq hdeg]

/-- `Prop L1280-1287` (bend-locus form): the family of real bend loci `{ V(Δ_S|_P) | P ∈ ℤ_S }`
depends only on `degMultiset S`. -/
theorem range_bendLocus_realDeltaW_eq_of_degMultiset_eq {S₁ S₂ : SupportSet}
    (hdeg : degMultiset S₁ = degMultiset S₂) :
    Set.range (fun P : S₁.monomials → ℤ ↦
        { w : ℝ | IsBendPoint S₁.monomials.attach (realDeltaW S₁ P w) }) =
      Set.range (fun P : S₂.monomials → ℤ ↦
        { w : ℝ | IsBendPoint S₂.monomials.attach (realDeltaW S₂ P w) }) := by
  have h1 : (fun P : S₁.monomials → ℤ ↦
        { w : ℝ | IsBendPoint S₁.monomials.attach (realDeltaW S₁ P w) }) =
      TropPartitionSum.bendLocus ∘ supportPartitionSum S₁ := by
    funext P
    exact (supportPartitionSum_bendLocus S₁ P).symm
  have h2 : (fun P : S₂.monomials → ℤ ↦
        { w : ℝ | IsBendPoint S₂.monomials.attach (realDeltaW S₂ P w) }) =
      TropPartitionSum.bendLocus ∘ supportPartitionSum S₂ := by
    funext P
    exact (supportPartitionSum_bendLocus S₂ P).symm
  rw [h1, h2, Set.range_comp, Set.range_comp, range_supportPartitionSum_eq_of_degMultiset_eq hdeg]

example :
    ∃ S₁ S₂ : SupportSet,
      S₁ ≠ S₂ ∧ S₁.k = 2 ∧ S₂.k = 3 ∧
        S₁.monomials = {Finsupp.single 1 1, Finsupp.single 2 2} ∧
        S₂.monomials = {Finsupp.single 3 1, Finsupp.single 0 1 + Finsupp.single 1 1} ∧
        degMultiset S₁ = degMultiset S₂ ∧
        Set.range (supportPartitionSum S₁) = Set.range (supportPartitionSum S₂) := by
  let m11 : ℕ →₀ ℕ := Finsupp.single 1 1
  let m22 : ℕ →₀ ℕ := Finsupp.single 2 2
  let m31 : ℕ →₀ ℕ := Finsupp.single 3 1
  let m01 : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have hne1 : m11 ≠ m22 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h; simp [m11, m22] at this
  have hne2 : m31 ≠ m01 := fun h ↦ by
    have := congrArg (fun f : ℕ →₀ ℕ ↦ f 3) h; simp [m31, m01] at this
  let S₁ : SupportSet := {
    k := 2
    hk := by omega
    monomials := {m11, m22}
    zero_notMem := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := congrArg (fun f : ℕ →₀ ℕ ↦ f 1) h.symm; simp [m11] at this
      · have := congrArg (fun f : ℕ →₀ ℕ ↦ f 2) h.symm; simp [m22] at this
    one_lt_card := Finset.one_lt_card.mpr ⟨m11, by simp, m22, by simp, hne1⟩
    order_le := by
      intro M hM i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl
      · have := Finset.mem_singleton.mp (Finsupp.support_single_subset hi); omega
      · have := Finset.mem_singleton.mp (Finsupp.support_single_subset hi); omega
    exists_order_eq := ⟨m22, by simp, by simp [m22]⟩
  }
  let S₂ : SupportSet := {
    k := 3
    hk := by omega
    monomials := {m31, m01}
    zero_notMem := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := congrArg (fun f : ℕ →₀ ℕ ↦ f 3) h.symm; simp [m31] at this
      · have := congrArg (fun f : ℕ →₀ ℕ ↦ f 0) h.symm; simp [m01] at this
    one_lt_card := Finset.one_lt_card.mpr ⟨m31, by simp, m01, by simp, hne2⟩
    order_le := by
      intro M hM i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hM
      rcases hM with rfl | rfl
      · have := Finset.mem_singleton.mp (Finsupp.support_single_subset hi); omega
      · have hi' := Finset.mem_union.mp (Finsupp.support_add hi)
        rcases hi' with h0 | h1
        · have := Finset.mem_singleton.mp (Finsupp.support_single_subset h0); omega
        · have := Finset.mem_singleton.mp (Finsupp.support_single_subset h1); omega
    exists_order_eq := ⟨m31, by simp, by simp [m31]⟩
  }
  have hdeg01 : diffDeg m01 = 2 := by
    rw [diffDeg_def, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hdeg : degMultiset S₁ = degMultiset S₂ := by
    have h1 : degMultiset S₁ = (1 : ℕ) ::ₘ {2} := by
      simp only [degMultiset, S₁]
      rw [Finset.insert_val_of_notMem (by simp [hne1]), Multiset.map_cons,
        Finset.singleton_val, Multiset.map_singleton, diffDeg_single, diffDeg_single]
    have h2 : degMultiset S₂ = (1 : ℕ) ::ₘ {2} := by
      simp only [degMultiset, S₂]
      rw [Finset.insert_val_of_notMem (by simp [hne2]), Multiset.map_cons,
        Finset.singleton_val, Multiset.map_singleton, diffDeg_single, hdeg01]
    exact h1.trans h2.symm
  refine ⟨S₁, S₂, fun h ↦ ?_, rfl, rfl, rfl, rfl, hdeg,
    range_supportPartitionSum_eq_of_degMultiset_eq hdeg⟩
  have hk := congrArg SupportSet.k h
  simp [S₁, S₂] at hk

/-- Repaired `Cor L1376-1382` (also covering homogeneous `S`): if `P ∉ Ω(S)`, then
`HSol_k(P, [k - 1]^c)` and `μ_ℝ(P, [k - 1]^c)` are finite. -/
theorem hahnTailElemSol_finite_of_notMem_omegaLocus {S : SupportSet}
    (P : S.monomials → ℤ) (hP : P ∉ omegaLocus S) :
    ({ φ ∈ elemSolSet (AddMonoidHom.id ℝ) P | ¬ IsInitNat ℝ S.k φ.order }).Finite ∧
    ({ φ ∈ minSolSet (hahnSolSet P) | ¬ IsInitNat ℝ S.k φ.order }).Finite := by
  let σ := supportPartitionSum S P
  let L := supportSortList S
  have hperm : L.Perm S.monomials.attach.toList := supportSortList_perm S
  have hnodup : L.Nodup :=
    (hperm.nodup_iff).mpr S.monomials.attach.nodup_toList
  have hmem_iff : ∀ M : S.monomials, M ∈ L ↔ M ∈ S.monomials.attach := by
    intro M; rw [hperm.mem_iff, Finset.mem_toList]
  have hno_van : ∀ d ∈ σ.degSet, ¬ σ.degSliceVanishes d := by
    intro d hd hvan
    have hdS : d ∈ S.degSet := by
      obtain ⟨i, hi⟩ := TropPartitionSum.mem_degSet_iff.mp hd
      rw [supportPartitionSum_part] at hi
      exact S.mem_degSet_iff.mpr ⟨(L[i.1]'i.2).1, (L[i.1]'i.2).2, hi⟩
    apply hP
    refine Set.mem_iUnion₂.mpr ⟨d, hdS, ?_⟩
    rcases isBendPoint_iff.mp hvan with ⟨hne, i₁, hi₁, i₂, hi₂, hij, hfi₁, hfi₂⟩
    classical
    rw [Finset.mem_filter] at hi₁ hi₂
    have hp₁ : diffDeg (L[i₁.1]'i₁.2).1 = d := (supportPartitionSum_part S P i₁).symm.trans hi₁.2
    have hp₂ : diffDeg (L[i₂.1]'i₂.2).1 = d := (supportPartitionSum_part S P i₂).symm.trans hi₂.2
    have hM₁_mem : (L[i₁.1]'i₁.2).1 ∈ S.degSlice d :=
      S.mem_degSlice_iff.mpr ⟨(L[i₁.1]'i₁.2).2, hp₁⟩
    have hM₂_mem : (L[i₂.1]'i₂.2).1 ∈ S.degSlice d :=
      S.mem_degSlice_iff.mpr ⟨(L[i₂.1]'i₂.2).2, hp₂⟩
    have hM12 : (⟨(L[i₁.1]'i₁.2).1, hM₁_mem⟩ : S.degSlice d) ≠
        ⟨(L[i₂.1]'i₂.2).1, hM₂_mem⟩ := by
      intro hEq
      have hval : (L[i₁.1]'i₁.2).1 = (L[i₂.1]'i₂.2).1 :=
        congrArg (fun x : S.degSlice d ↦ x.1) hEq
      have hidx := (List.nodup_iff_injective_getElem.mp hnodup)
        (a₁ := ⟨i₁.1, i₁.2⟩) (a₂ := ⟨i₂.1, i₂.2⟩) (Subtype.ext hval)
      exact hij (Fin.ext (congrArg Fin.val hidx))
    let fS : S.degSlice d → WithTop ℝ := fun M ↦
      ((P ⟨M.1, S.degSlice_subset d M.2⟩ + kWeight S.k M.1 : ℝ) : WithTop ℝ)
    let fσ : Fin σ.s → WithTop ℝ := fun i ↦ ((σ.coeff i : ℝ) : WithTop ℝ)
    have hfσ_eq : ∀ i : Fin σ.s,
        fσ i = ((P (L[i.1]'i.2) + kWeight S.k (L[i.1]'i.2).1 : ℝ) : WithTop ℝ) := fun i ↦ by
      simp only [fσ, σ, supportPartitionSum_coeff, L]
      congr 1; push_cast; rfl
    have hinf_eq :
        (S.degSlice d).attach.inf fS =
          (Finset.univ.filter fun i : Fin σ.s ↦ σ.part i = d).inf fσ := by
      apply le_antisymm
      · refine Finset.le_inf fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi
        have hp_i : diffDeg (L[i.1]'i.2).1 = d := (supportPartitionSum_part S P i).symm.trans hi.2
        have hMi : (L[i.1]'i.2).1 ∈ S.degSlice d := S.mem_degSlice_iff.mpr ⟨(L[i.1]'i.2).2, hp_i⟩
        have hfeq : fσ i = fS ⟨(L[i.1]'i.2).1, hMi⟩ := by rw [hfσ_eq i]
        rw [hfeq]
        exact Finset.inf_le (f := fS) (Finset.mem_attach _ ⟨(L[i.1]'i.2).1, hMi⟩)
      · refine Finset.le_inf fun M _ ↦ ?_
        have hM_L : (⟨M.1, S.degSlice_subset d M.2⟩ : S.monomials) ∈ L :=
          (hmem_iff _).mpr (Finset.mem_attach _ _)
        obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hM_L
        let i' : Fin σ.s := ⟨i, hi_lt⟩
        have hi_f : i' ∈ Finset.univ.filter fun j : Fin σ.s ↦ σ.part j = d := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [supportPartitionSum_part]
          change diffDeg (L[i]'hi_lt).1 = d
          rw [hi_eq]; exact (S.mem_degSlice_iff.mp M.2).2
        have heq_f : fσ i' = fS M := by
          rw [hfσ_eq i']
          change ((P (L[i]'hi_lt) + kWeight S.k (L[i]'hi_lt).1 : ℝ) : WithTop ℝ) = fS M
          rw [hi_eq]
        rw [← heq_f]
        exact Finset.inf_le hi_f
    have hfi₁' : fS ⟨(L[i₁.1]'i₁.2).1, hM₁_mem⟩ = (S.degSlice d).attach.inf fS := by
      have h1 : fS ⟨(L[i₁.1]'i₁.2).1, hM₁_mem⟩ = fσ i₁ := (hfσ_eq i₁).symm
      rw [h1, hinf_eq]; exact hfi₁
    have hfi₂' : fS ⟨(L[i₂.1]'i₂.2).1, hM₂_mem⟩ = (S.degSlice d).attach.inf fS := by
      have h2 : fS ⟨(L[i₂.1]'i₂.2).1, hM₂_mem⟩ = fσ i₂ := (hfσ_eq i₂).symm
      rw [h2, hinf_eq]; exact hfi₂
    refine isBendPoint_iff.mpr ⟨by rw [hinf_eq]; exact hne, ⟨(L[i₁.1]'i₁.2).1, hM₁_mem⟩,
      Finset.mem_attach _ _, ⟨(L[i₂.1]'i₂.2).1, hM₂_mem⟩, Finset.mem_attach _ _,
      hM12, hfi₁', hfi₂'⟩
  have hσ_fin : σ.bendLocus.Finite :=
    (TropPartitionSum.isOfPolynomialType_of_forall_not_degSliceVanishes hno_van).2
  have hmap_fin : ({ φ ∈ elemSolSet (AddMonoidHom.id ℝ) P |
      ¬ IsInitNat ℝ S.k φ.order }).Finite := by
    have hsub : { φ ∈ elemSolSet (AddMonoidHom.id ℝ) P | ¬ IsInitNat ℝ S.k φ.order } ⊆
        (fun w : ℝ ↦ HahnSeries.single (w + (S.k : ℝ)) (1 : BoolSemifield)) '' σ.bendLocus := by
      intro φ ⟨hφ, hni⟩
      have hpi : piK S.k φ = φ := (mem_elemSolSet_iff _).mp hφ |>.2
      have h0 : φ ≠ 0 := fun h ↦ zero_notMem_tropSolSet _ P (h ▸ ((mem_elemSolSet_iff _).mp hφ).1)
      have hsing : φ = HahnSeries.single φ.order 1 := hpi.symm.trans (piK_of_not_isInitNat h0 hni)
      refine ⟨φ.order - (S.k : ℝ), ?_, ?_⟩
      · have hbend_φ := ((mem_elemSolSet_iff _).mp hφ).1
        rw [mem_tropSolSet_iff, isBendPoint_iff] at hbend_φ
        have hcongr_term : ∀ M : S.monomials,
            otdeTermOrd (AddMonoidHom.id ℝ) P φ M = realDeltaW S P (φ.order - (S.k : ℝ)) M := by
          intro M
          have hMk : diffOrder M.1 ≤ S.k := diffOrder_le_iff.mpr (S.order_le M.1 M.2)
          have hinit0 : initFinset S.k φ = ∅ := by
            ext n; rw [mem_initFinset_iff, hsing, support_single_of_ne one_ne_zero,
              Set.mem_singleton_iff]
            simp only [Finset.notMem_empty, iff_false]
            rintro ⟨hnk, hEq⟩
            exact hni (isInitNat_real.mpr ⟨n, hnk, by simpa [nsmul_eq_mul] using hEq.symm⟩)
          have htail0 : tailSeries S.k φ = HahnSeries.single φ.order 1 := by
            ext r
            by_cases hr : r = φ.order
            · subst hr
              have hm : φ.order ∈ (tailSeries S.k φ).support := by
                rw [support_tailSeries]
                exact ⟨(mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr h0), hni⟩
              rw [BoolSemifield.ne_zero_iff_eq_one.mp ((mem_support _ _).mp hm),
                coeff_single_same]
            · have hnm : r ∉ (tailSeries S.k φ).support := by
                rw [support_tailSeries, hsing, support_single_of_ne one_ne_zero]
                exact fun h ↦ hr h.1
              have hc0 : (tailSeries S.k φ).coeff r = 0 := not_not.mp ((mem_support _ _).not.mp hnm)
              rw [hc0, coeff_single_of_ne hr]
          have heq_ord : ((φ.order : ℝ) : WithTop ℝ) =
              (((S.k : ℝ) + (φ.order - (S.k : ℝ)) : ℝ) : WithTop ℝ) := by
            congr 1; ring
          rw [otdeTermOrd_apply,
            orderTop_diffMonomialEval_piK_eq_evalAt zero_lt_one shift_real_exists
              (AddMonoidHom.id ℝ) rfl hMk hpi h0,
            hinit0, htail0, HahnSeries.orderTop_single one_ne_zero, WithTop.map_coe,
            AddMonoidHom.id_apply]
          conv_lhs => rw [heq_ord, evalAt_empty_add]
          rfl
        have hcongr_σ : ∀ i : Fin σ.s,
            σ.termVal ((φ.order - (S.k : ℝ) : ℝ) : WithTop ℝ) i =
              realDeltaW S P (φ.order - (S.k : ℝ)) (L[i.1]'i.2) := by
          intro i
          rw [TropPartitionSum.termVal_coe, realDeltaW_apply, ← WithTop.coe_add]
          congr 1
          rw [supportPartitionSum_coeff, supportPartitionSum_part]
          push_cast; ring
        have hinf_eq :
            Finset.univ.inf (σ.termVal ((φ.order - (S.k : ℝ) : ℝ) : WithTop ℝ)) =
              S.monomials.attach.inf (otdeTermOrd (AddMonoidHom.id ℝ) P φ) := by
          apply le_antisymm
          · refine Finset.le_inf fun M _ ↦ ?_
            have hM_L : M ∈ L := (hmem_iff M).mpr (Finset.mem_attach _ _)
            obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hM_L
            let i' : Fin σ.s := ⟨i, hi_lt⟩
            rw [hcongr_term M, ← hi_eq]
            change Finset.univ.inf (σ.termVal ((φ.order - (S.k : ℝ) : ℝ) : WithTop ℝ)) ≤
              realDeltaW S P (φ.order - (S.k : ℝ)) (L[i'.1]'i'.2)
            rw [← hcongr_σ i']
            exact Finset.inf_le (Finset.mem_univ i')
          · refine Finset.le_inf fun i _ ↦ ?_
            rw [hcongr_σ i, ← hcongr_term (L[i.1]'i.2)]
            exact Finset.inf_le (Finset.mem_attach _ _)
        rcases hbend_φ with ⟨hne, M₁, _, M₂, _, hM12, hfm₁, hfm₂⟩
        obtain ⟨i₁, hi₁_lt, hi₁⟩ :=
          List.mem_iff_getElem.mp ((hmem_iff M₁).mpr (Finset.mem_attach _ _))
        obtain ⟨i₂, hi₂_lt, hi₂⟩ :=
          List.mem_iff_getElem.mp ((hmem_iff M₂).mpr (Finset.mem_attach _ _))
        let j₁ : Fin σ.s := ⟨i₁, hi₁_lt⟩
        let j₂ : Fin σ.s := ⟨i₂, hi₂_lt⟩
        have hj₁ : L[j₁.1]'j₁.2 = M₁ := hi₁
        have hj₂ : L[j₂.1]'j₂.2 = M₂ := hi₂
        have hij : j₁ ≠ j₂ := fun hEq ↦ hM12 (hj₁.symm.trans (hEq ▸ hj₂))
        refine TropPartitionSum.mem_bendLocus_iff.mpr (isBendPoint_iff.mpr
          ⟨by rw [hinf_eq]; exact hne, j₁, Finset.mem_univ _, j₂, Finset.mem_univ _,
            hij, ?_, ?_⟩)
        · rw [hinf_eq, hcongr_σ j₁, hj₁, ← hcongr_term M₁]; exact hfm₁
        · rw [hinf_eq, hcongr_σ j₂, hj₂, ← hcongr_term M₂]; exact hfm₂
      · dsimp only; rw [sub_add_cancel, ← hsing]
    exact (hσ_fin.image _).subset hsub
  refine ⟨hmap_fin, hmap_fin.subset fun φ ⟨hφ, hni⟩ ↦ ⟨?_, hni⟩⟩
  rw [mem_minSolSet_iff] at hφ
  have hφ' : φ ∈ minSolSet (tropSolSet (AddMonoidHom.id ℝ) P) :=
    mem_minSolSet_iff.mpr
      ⟨mem_hahnSolSet_iff.mp hφ.1, fun ψ hψ hs ↦ hφ.2 ψ (mem_hahnSolSet_iff.mpr hψ) hs⟩
  have hφ'_mem := mem_minSolSet_iff.mp hφ'
  rw [mem_elemSolSet_iff]
  refine ⟨hφ'_mem.1, ?_⟩
  have hpi_sol := (mem_elemSolSet_iff _).mp (piK_mem_elemSolSet shift_real_exists _ hφ'_mem.1)
  exact hφ'_mem.2 (piK S.k φ) hpi_sol.1 (support_piK_subset S.k φ)

end OmegaLocus

end Papers.arxiv_2606_21829
