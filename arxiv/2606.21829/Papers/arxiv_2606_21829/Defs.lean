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

public import Papers.arxiv_2606_21829.BoolHahn

/-!
# Support Sets, Tropical Solutions, and Zero-Order Solutions

This module formalizes OTDE support sets `SupportSet` (`def:supsetk`), tropical vanishing
(`IsBendPoint`, `IsTropVanishing`), OTDE evaluations `otdeTermOrd` and `otdeInfOrd`, tropical
solution sets (`tropSolSet`, `natSolSet`, `laurentSolSet`, `hahnSolSet`, `minSolSet`), sum closure
in the linear case (`ex:lin_case`), and the sharp repair of `prop:equaltozerosols`
(`otdeInfOrd_eq_top_iff`).

## Main declarations

- `SupportSet`, `SupportSet.IsHomogeneous`, `SupportSet.IsLinear`, `SupportSet.minOrder`,
  `SupportSet.degSet`, `SupportSet.minDeg`, `SupportSet.maxDeg`, `SupportSet.degSlice`
- `IsBendPoint`, `IsTropVanishing`, `otdeTermOrd`, `otdeInfOrd`
- `tropSolSet`, `natSolSet`, `laurentSolSet`, `hahnSolSet`, `minSolSet`
- `zero_notMem_tropSolSet`, `add_mem_tropSolSet_of_deg_eq_one`
- `iterate_tropDeriv_eq_zero_iff`, `otdeInfOrd_eq_top_iff`, `otdeInfOrd_eq_top_iff_nat`
-/

public section

namespace Papers.arxiv_2606_21829

open HahnSeries

/-! ### 1. Support sets and tropical vanishing -/

section SupportSetsAndSol

/-- A support set of differential order `k > 0` (`def:supsetk`): a finite subset
`S ⊂ ℕ^[k]` with `0 ∉ S`, `#S > 1`, and at least one monomial containing `y_k`. -/
@[ext]
structure SupportSet where
  /-- Differential order `k > 0`. -/
  k : ℕ
  /-- Positivity of the differential order. -/
  hk : 0 < k
  /-- Finite set of differential monomials `M ∈ ℕ^[k]`. -/
  monomials : Finset (ℕ →₀ ℕ)
  /-- No constant term (`0 ∉ S`). -/
  zero_notMem : 0 ∉ monomials
  /-- At least two distinct monomials (`#S > 1`). -/
  one_lt_card : 1 < monomials.card
  /-- Every variable `y_i` appearing in `S` has order `i ≤ k`. -/
  order_le : ∀ M ∈ monomials, ∀ i ∈ M.support, i ≤ k
  /-- At least one monomial of `S` has positive exponent in `y_k`. -/
  exists_order_eq : ∃ M ∈ monomials, M k ≠ 0

namespace SupportSet

theorem nonempty (S : SupportSet) : S.monomials.Nonempty :=
  Finset.card_pos.mp (Nat.zero_lt_of_lt S.one_lt_card)

/-- Minimum differential order `min_{M ∈ S} ord(M)` across monomials in `S`. -/
def minOrder (S : SupportSet) : ℕ :=
  S.monomials.inf' S.nonempty diffOrder

theorem minOrder_def (S : SupportSet) :
    S.minOrder = S.monomials.inf' S.nonempty diffOrder := by
  rfl

theorem minOrder_le {S : SupportSet} {M : ℕ →₀ ℕ} (hM : M ∈ S.monomials) :
    S.minOrder ≤ diffOrder M :=
  Finset.inf'_le diffOrder hM

theorem exists_eq_minOrder (S : SupportSet) :
    ∃ M ∈ S.monomials, diffOrder M = S.minOrder := by
  rw [minOrder_def]
  obtain ⟨M, hM, hm⟩ := Finset.exists_mem_eq_inf' S.nonempty diffOrder
  exact ⟨M, hM, hm.symm⟩

/-- Set of degrees `deg(S) = { deg(M) | M ∈ S }` (`def:degrees_of_a_support_set`). -/
def degSet (S : SupportSet) : Finset ℕ := S.monomials.image diffDeg

theorem degSet_def (S : SupportSet) : S.degSet = S.monomials.image diffDeg := by
  rfl

theorem degSet_nonempty (S : SupportSet) : S.degSet.Nonempty :=
  S.nonempty.image diffDeg

/-- A support set `S` is homogeneous if all monomials in `S` share a single degree. -/
def IsHomogeneous (S : SupportSet) : Prop := S.degSet.card = 1

theorem isHomogeneous_iff (S : SupportSet) : S.IsHomogeneous ↔ S.degSet.card = 1 :=
  Iff.rfl

/-- Linear support set `S = {e_0, ..., e_k}` of order `k` (`ex:lin_case`). -/
def IsLinear (S : SupportSet) : Prop :=
  S.monomials = (Finset.range (S.k + 1)).image (fun i ↦ Finsupp.single i 1)

theorem isLinear_iff (S : SupportSet) :
    S.IsLinear ↔ S.monomials = (Finset.range (S.k + 1)).image (fun i ↦ Finsupp.single i 1) :=
  Iff.rfl

/-- Minimal degree occurring in `S`. -/
def minDeg (S : SupportSet) : ℕ := S.degSet.min' S.degSet_nonempty

theorem minDeg_def (S : SupportSet) : S.minDeg = S.degSet.min' S.degSet_nonempty := by
  rfl

/-- Maximal degree occurring in `S`. -/
def maxDeg (S : SupportSet) : ℕ := S.degSet.max' S.degSet_nonempty

theorem maxDeg_def (S : SupportSet) : S.maxDeg = S.degSet.max' S.degSet_nonempty := by
  rfl

/-- Subset `S_d = { M ∈ S | deg(M) = d }` of degree-`d` monomials. -/
def degSlice (S : SupportSet) (d : ℕ) : Finset (ℕ →₀ ℕ) :=
  S.monomials.filter fun M ↦ diffDeg M = d

theorem degSlice_def (S : SupportSet) (d : ℕ) :
    S.degSlice d = S.monomials.filter fun M ↦ diffDeg M = d := by
  rfl

/-- Subset `S_0 = S_min` of minimal-degree monomials in `S`. -/
def minDegSlice (S : SupportSet) : Finset (ℕ →₀ ℕ) := S.degSlice S.minDeg

theorem minDegSlice_def (S : SupportSet) : S.minDegSlice = S.degSlice S.minDeg := by
  rfl

/-- Subset `S_max` of maximal-degree monomials in `S`. -/
def maxDegSlice (S : SupportSet) : Finset (ℕ →₀ ℕ) := S.degSlice S.maxDeg

theorem maxDegSlice_def (S : SupportSet) : S.maxDegSlice = S.degSlice S.maxDeg := by
  rfl

theorem degSlice_subset (S : SupportSet) (d : ℕ) : S.degSlice d ⊆ S.monomials :=
  Finset.filter_subset _ _

@[simp]
theorem mem_degSet_iff {S : SupportSet} {d : ℕ} :
    d ∈ S.degSet ↔ ∃ M ∈ S.monomials, diffDeg M = d := by
  rw [degSet_def, Finset.mem_image]

@[simp]
theorem mem_degSlice_iff {S : SupportSet} {d : ℕ} {M : ℕ →₀ ℕ} :
    M ∈ S.degSlice d ↔ M ∈ S.monomials ∧ diffDeg M = d := by
  rw [degSlice_def, Finset.mem_filter]

theorem minDegSlice_subset (S : SupportSet) : S.minDegSlice ⊆ S.monomials :=
  (S.minDegSlice_def ▸ S.degSlice_subset S.minDeg)

theorem maxDegSlice_subset (S : SupportSet) : S.maxDegSlice ⊆ S.monomials :=
  (S.maxDegSlice_def ▸ S.degSlice_subset S.maxDeg)

@[simp]
theorem mem_minDegSlice_iff {S : SupportSet} {M : ℕ →₀ ℕ} :
    M ∈ S.minDegSlice ↔ M ∈ S.monomials ∧ diffDeg M = S.minDeg := by
  rw [minDegSlice_def, mem_degSlice_iff]

@[simp]
theorem mem_maxDegSlice_iff {S : SupportSet} {M : ℕ →₀ ℕ} :
    M ∈ S.maxDegSlice ↔ M ∈ S.monomials ∧ diffDeg M = S.maxDeg := by
  rw [maxDegSlice_def, mem_degSlice_iff]

theorem minDeg_pos (S : SupportSet) : 0 < S.minDeg := by
  rw [minDeg_def]
  obtain ⟨M, hM, hd⟩ := Finset.mem_image.mp (Finset.min'_mem S.degSet S.degSet_nonempty)
  rw [← hd, diffDeg_pos_iff]
  exact fun h0 ↦ S.zero_notMem (h0 ▸ hM)

theorem minDeg_le_diffDeg {S : SupportSet} {M : ℕ →₀ ℕ} (hM : M ∈ S.monomials) :
    S.minDeg ≤ diffDeg M :=
  Finset.min'_le S.degSet (diffDeg M) (Finset.mem_image_of_mem diffDeg hM)

theorem diffDeg_le_maxDeg {S : SupportSet} {M : ℕ →₀ ℕ} (hM : M ∈ S.monomials) :
    diffDeg M ≤ S.maxDeg :=
  Finset.le_max' S.degSet (diffDeg M) (Finset.mem_image_of_mem diffDeg hM)

end SupportSet

/-- Bend-locus condition (`" = " 0_𝕋`, Remark `rem:notation_trop_van`): the finite infimum over
`s` is `< ⊤` and attained at two distinct indices `x ≠ y` in `s`. -/
def IsBendPoint {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ) : Prop :=
  s.inf f ≠ ⊤ ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = s.inf f ∧ f y = s.inf f

theorem isBendPoint_def {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ) :
    IsBendPoint s f =
      (s.inf f ≠ ⊤ ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = s.inf f ∧ f y = s.inf f) := by
  rfl

@[simp]
theorem isBendPoint_iff {ι : Type*} {s : Finset ι} {f : ι → WithTop ℝ} :
    IsBendPoint s f ↔
      s.inf f ≠ ⊤ ∧ ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = s.inf f ∧ f y = s.inf f :=
  Iff.rfl

/-- Full tropical vanishing (`= 0_𝕋` or `" = " 0_𝕋`, Remark `rem:notation_trop_van`):
either `s.inf f = ⊤` or `IsBendPoint s f`. -/
def IsTropVanishing {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ) : Prop :=
  s.inf f = ⊤ ∨ IsBendPoint s f

theorem isTropVanishing_def {ι : Type*} (s : Finset ι) (f : ι → WithTop ℝ) :
    IsTropVanishing s f = (s.inf f = ⊤ ∨ IsBendPoint s f) := by
  rfl

@[simp]
theorem isTropVanishing_iff {ι : Type*} {s : Finset ι} {f : ι → WithTop ℝ} :
    IsTropVanishing s f ↔ s.inf f = ⊤ ∨ IsBendPoint s f :=
  Iff.rfl

/-- Tropical evaluation of a single monomial term `a_M + ord_t(E_M(φ))` in `WithTop ℝ`, along
an additive order embedding `toReal : Γ →+ ℝ`. -/
noncomputable def otdeTermOrd {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (toReal : Γ →+ ℝ) {S : SupportSet}
    (P : S.monomials → ℤ) (φ : HahnSeries Γ BoolSemifield) (M : S.monomials) : WithTop ℝ :=
  ((P M : ℝ) : WithTop ℝ) + WithTop.map toReal (diffMonomialEval M.1 φ).orderTop

@[simp]
theorem otdeTermOrd_apply {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (toReal : Γ →+ ℝ) {S : SupportSet}
    (P : S.monomials → ℤ) (φ : HahnSeries Γ BoolSemifield) (M : S.monomials) :
    otdeTermOrd toReal P φ M =
      ((P M : ℝ) : WithTop ℝ) + WithTop.map toReal (diffMonomialEval M.1 φ).orderTop := by
  rfl

/-- Overall `t`-adic order `ord_t(P(φ)) = min_{M ∈ S} (a_M + ord_t(E_M(φ)))` in `WithTop ℝ`. -/
noncomputable def otdeInfOrd {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (toReal : Γ →+ ℝ) {S : SupportSet}
    (P : S.monomials → ℤ) (φ : HahnSeries Γ BoolSemifield) : WithTop ℝ :=
  S.monomials.attach.inf (otdeTermOrd toReal P φ)

theorem otdeInfOrd_def {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (toReal : Γ →+ ℝ) {S : SupportSet}
    (P : S.monomials → ℤ) (φ : HahnSeries Γ BoolSemifield) :
    otdeInfOrd toReal P φ = S.monomials.attach.inf (otdeTermOrd toReal P φ) := by
  rfl

/-- Generic tropical solution set `Sol_{BoolSemifield⟦Γ⟧}(P)` (`def:Laurent_tropsols`,
`def:Hahn_tropsols`), consisting of `φ` for which `ord_t(P(φ))` attains a finite minimum at
least twice. -/
noncomputable def tropSolSet {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (toReal : Γ →+ ℝ) {S : SupportSet}
    (P : S.monomials → ℤ) : Set (HahnSeries Γ BoolSemifield) :=
  { φ | IsBendPoint S.monomials.attach (otdeTermOrd toReal P φ) }

@[simp]
theorem mem_tropSolSet_iff {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (toReal : Γ →+ ℝ) {S : SupportSet}
    {P : S.monomials → ℤ} {φ : HahnSeries Γ BoolSemifield} :
    φ ∈ tropSolSet toReal P ↔ IsBendPoint S.monomials.attach (otdeTermOrd toReal P φ) :=
  Iff.rfl

/-- Formal power-series tropical solution set `Sol(P) ⊆ BoolSemifield⟦ℕ⟧`. -/
noncomputable def natSolSet {S : SupportSet} (P : S.monomials → ℤ) :
    Set (HahnSeries ℕ BoolSemifield) :=
  tropSolSet (Nat.castAddMonoidHom ℝ) P

/-- Laurent tropical solution set `LSol(P) ⊆ BoolSemifield⟦ℤ⟧`. -/
noncomputable def laurentSolSet {S : SupportSet} (P : S.monomials → ℤ) :
    Set (HahnSeries ℤ BoolSemifield) :=
  tropSolSet (Int.castRingHom ℝ).toAddMonoidHom P

/-- Hahn tropical solution set `HSol(P) ⊆ BoolSemifield⟦ℝ⟧`. -/
noncomputable def hahnSolSet {S : SupportSet} (P : S.monomials → ℤ) :
    Set (HahnSeries ℝ BoolSemifield) :=
  tropSolSet (AddMonoidHom.id ℝ) P

@[simp]
theorem mem_natSolSet_iff {S : SupportSet} {P : S.monomials → ℤ}
    {φ : HahnSeries ℕ BoolSemifield} :
    φ ∈ natSolSet P ↔ φ ∈ tropSolSet (Nat.castAddMonoidHom ℝ) P :=
  Iff.rfl

@[simp]
theorem mem_laurentSolSet_iff {S : SupportSet} {P : S.monomials → ℤ}
    {φ : HahnSeries ℤ BoolSemifield} :
    φ ∈ laurentSolSet P ↔ φ ∈ tropSolSet (Int.castRingHom ℝ).toAddMonoidHom P :=
  Iff.rfl

@[simp]
theorem mem_hahnSolSet_iff {S : SupportSet} {P : S.monomials → ℤ}
    {φ : HahnSeries ℝ BoolSemifield} :
    φ ∈ hahnSolSet P ↔ φ ∈ tropSolSet (AddMonoidHom.id ℝ) P :=
  Iff.rfl

/-- Minimal elements `μ(A)` of a set `A ⊆ BoolSemifield⟦Γ⟧` under support inclusion. -/
def minSolSet {Γ : Type*} [PartialOrder Γ] (A : Set (HahnSeries Γ BoolSemifield)) :
    Set (HahnSeries Γ BoolSemifield) :=
  { φ ∈ A | ∀ ψ ∈ A, ψ.support ⊆ φ.support → ψ = φ }

@[simp]
theorem mem_minSolSet_iff {Γ : Type*} [PartialOrder Γ]
    {A : Set (HahnSeries Γ BoolSemifield)} {φ : HahnSeries Γ BoolSemifield} :
    φ ∈ minSolSet A ↔ φ ∈ A ∧ ∀ ψ ∈ A, ψ.support ⊆ φ.support → ψ = φ :=
  Iff.rfl

theorem minSolSet_subset {Γ : Type*} [PartialOrder Γ] (A : Set (HahnSeries Γ BoolSemifield)) :
    minSolSet A ⊆ A := fun _ h ↦ h.1

theorem zero_notMem_tropSolSet {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (toReal : Γ →+ ℝ) {S : SupportSet}
    (P : S.monomials → ℤ) : (0 : HahnSeries Γ BoolSemifield) ∉ tropSolSet toReal P := by
  intro hbend
  have hzero_it : ∀ n : ℕ, tropDeriv^[n] (0 : HahnSeries Γ BoolSemifield) = 0 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, tropDeriv_zero]
  have hne : ∀ M : S.monomials, diffMonomialEval M.1 (0 : HahnSeries Γ BoolSemifield) = 0 := by
    intro M
    have hM0 : M.1 ≠ 0 := fun h0 ↦ S.zero_notMem (h0 ▸ M.2)
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hM0
    have hmi : M.1 i ≠ 0 := Finsupp.mem_support_iff.mp hi
    have hfac : ((tropDeriv^[i] (0 : HahnSeries Γ BoolSemifield)) ^ M.1 i) = 0 := by
      rw [hzero_it i, zero_pow hmi]
    rw [diffMonomialEval_def, Finsupp.prod]
    exact Finset.prod_eq_zero hi hfac
  have htop : otdeInfOrd toReal P (0 : HahnSeries Γ BoolSemifield) = ⊤ := by
    rw [otdeInfOrd_def]
    refine top_unique (Finset.le_inf fun M _ ↦ ?_)
    simp [otdeTermOrd_apply, hne M]
  exact hbend.1 htop

/-- Sum closure of linear `OTDE` solutions (`ex:lin_case`): for a homogeneous linear `OTDE` of
degree `1`, `tropSolSet toReal P` is closed under addition (`∪` of supports). -/
theorem add_mem_tropSolSet_of_deg_eq_one {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ] (toReal : Γ →+ ℝ) (hmono : StrictMono toReal)
    {S : SupportSet} (hlin : ∀ M ∈ S.monomials, diffDeg M = 1) (P : S.monomials → ℤ)
    {φ ψ : HahnSeries Γ BoolSemifield} (hφ : φ ∈ tropSolSet toReal P)
    (hψ : ψ ∈ tropSolSet toReal P) : φ + ψ ∈ tropSolSet toReal P := by
  have hsingle : ∀ M ∈ S.monomials, ∃ i : ℕ, M = Finsupp.single i 1 := by
    intro M hM
    have hdeg := hlin M hM
    rw [diffDeg_eq_sum] at hdeg
    have hne : M ≠ 0 := fun h0 ↦ S.zero_notMem (h0 ▸ hM)
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hm_ge : 1 ≤ M i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    have hle : M i ≤ 1 := hdeg ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    have hmi : M i = 1 := le_antisymm hle hm_ge
    refine ⟨i, Finsupp.ext fun j ↦ ?_⟩
    by_cases hij : j = i
    · subst hij; simp [hmi]
    · simp only [Finsupp.single_apply, ite_eq_right (Ne.symm hij)]
      by_contra hj0
      have hj_mem : j ∈ M.support := Finsupp.mem_support_iff.mpr hj0
      have hge2 : 2 ≤ ∑ k ∈ M.support, M k := by
        calc 2 = M i + 1 := by omega
          _ ≤ M i + M j := Nat.add_le_add_left (Nat.pos_of_ne_zero hj0) _
          _ ≤ ∑ k ∈ M.support, M k := by
            rw [← Finset.add_sum_erase M.support M hi]
            exact Nat.add_le_add_left (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hij, hj_mem⟩)) _
      omega
  have hit_add : ∀ i : ℕ, tropDeriv^[i] (φ + ψ) = tropDeriv^[i] φ + tropDeriv^[i] ψ := by
    intro i; induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply', ih, tropDeriv_add]
  have hord_add : ∀ x y : HahnSeries Γ BoolSemifield,
      (x + y).orderTop = x.orderTop ⊓ y.orderTop := by
    intro x y; classical
    by_cases hx : x = 0
    · subst hx; simp
    · by_cases hy : y = 0
      · subst hy; simp
      · have hxy : x + y ≠ 0 := by
          intro h0
          have he : (x + y).support = ∅ := h0 ▸ support_zero
          rw [support_bool_add, Set.union_empty_iff] at he
          exact hx (support_eq_empty_iff.mp he.1)
        refine le_antisymm (le_inf ?_ ?_) ?_
        · rw [← order_eq_orderTop_of_ne_zero hx]
          have hmem_x : x.order ∈ (x + y).support := by
            rw [support_bool_add]
            exact Or.inl ((mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hx))
          exact orderTop_le_of_coeff_ne_zero ((mem_support _ _).mp hmem_x)
        · rw [← order_eq_orderTop_of_ne_zero hy]
          have hmem_y : y.order ∈ (x + y).support := by
            rw [support_bool_add]
            exact Or.inr ((mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hy))
          exact orderTop_le_of_coeff_ne_zero ((mem_support _ _).mp hmem_y)
        · have hxle : x.orderTop ⊓ y.orderTop ≤ x.orderTop := inf_le_left
          have hyle : x.orderTop ⊓ y.orderTop ≤ y.orderTop := inf_le_right
          rw [← order_eq_orderTop_of_ne_zero hxy]
          have hmem : (x + y).order ∈ (x + y).support :=
            (mem_support _ _).mpr (HahnSeries.coeff_order_eq_zero.not.mpr hxy)
          rw [support_bool_add] at hmem
          rcases hmem with hmem | hmem
          · exact le_trans hxle (orderTop_le_of_coeff_ne_zero ((mem_support _ _).mp hmem))
          · exact le_trans hyle (orderTop_le_of_coeff_ne_zero ((mem_support _ _).mp hmem))
  have hmap_inf : ∀ a b : WithTop Γ,
      WithTop.map toReal (a ⊓ b) = WithTop.map toReal a ⊓ WithTop.map toReal b := by
    intro a b
    induction a using WithTop.recTopCoe with
    | top =>
      induction b using WithTop.recTopCoe with
      | top => simp
      | coe b => simp
    | coe a =>
      induction b using WithTop.recTopCoe with
      | top => simp
      | coe b =>
        rcases le_total a b with hab | hba
        · rw [inf_of_le_left (WithTop.coe_le_coe.mpr hab), WithTop.map_coe, WithTop.map_coe,
            inf_of_le_left (WithTop.coe_le_coe.mpr (hmono.monotone hab))]
        · rw [inf_of_le_right (WithTop.coe_le_coe.mpr hba), WithTop.map_coe, WithTop.map_coe,
            inf_of_le_right (WithTop.coe_le_coe.mpr (hmono.monotone hba))]
  have hterm_min : ∀ M : S.monomials,
      otdeTermOrd toReal P (φ + ψ) M =
        otdeTermOrd toReal P φ M ⊓ otdeTermOrd toReal P ψ M := by
    intro M
    obtain ⟨i, hi⟩ := hsingle M.1 M.2
    simp only [otdeTermOrd_apply, hi, diffMonomialEval_single, pow_one, hit_add, hord_add,
      hmap_inf]
    induction (WithTop.map toReal (tropDeriv^[i] φ).orderTop) using WithTop.recTopCoe with
    | top => simp
    | coe a =>
      induction (WithTop.map toReal (tropDeriv^[i] ψ).orderTop) using WithTop.recTopCoe with
      | top => simp
      | coe b =>
        rcases le_total a b with hab | hba
        · rw [inf_of_le_left (WithTop.coe_le_coe.mpr hab), ← WithTop.coe_add,
            ← WithTop.coe_add, inf_of_le_left (WithTop.coe_le_coe.mpr (by gcongr))]
        · rw [inf_of_le_right (WithTop.coe_le_coe.mpr hba), ← WithTop.coe_add,
            ← WithTop.coe_add, inf_of_le_right (WithTop.coe_le_coe.mpr (by gcongr))]
  have hfin_inf_distrib : ∀ (s : Finset S.monomials) (f g : S.monomials → WithTop ℝ),
      s.inf (fun m ↦ f m ⊓ g m) = s.inf f ⊓ s.inf g := fun s f g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      simp only [Finset.inf_insert, ih]
      ac_rfl
  have hinf_eq :
      S.monomials.attach.inf (otdeTermOrd toReal P (φ + ψ)) =
        S.monomials.attach.inf (otdeTermOrd toReal P φ) ⊓
          S.monomials.attach.inf (otdeTermOrd toReal P ψ) := by
    rw [Finset.inf_congr rfl fun M _ ↦ hterm_min M, hfin_inf_distrib]
  rw [mem_tropSolSet_iff, isBendPoint_iff, hinf_eq]
  rcases hφ with ⟨hφ_ne, x₁, hx₁, y₁, hy₁, hne₁, hfx₁, hfy₁⟩
  rcases hψ with ⟨hψ_ne, x₂, hx₂, y₂, hy₂, hne₂, hfx₂, hfy₂⟩
  have hne_top :
      S.monomials.attach.inf (otdeTermOrd toReal P φ) ⊓
        S.monomials.attach.inf (otdeTermOrd toReal P ψ) ≠ ⊤ := by
    simp [hφ_ne, hψ_ne]
  refine ⟨hne_top, ?_⟩
  rcases le_total
      (S.monomials.attach.inf (otdeTermOrd toReal P φ))
      (S.monomials.attach.inf (otdeTermOrd toReal P ψ)) with hle | hle
  · refine ⟨x₁, hx₁, y₁, hy₁, hne₁, ?_, ?_⟩
    · rw [hterm_min, hfx₁, inf_of_le_left hle, inf_of_le_left (hle.trans (Finset.inf_le hx₁))]
    · rw [hterm_min, hfy₁, inf_of_le_left hle, inf_of_le_left (hle.trans (Finset.inf_le hy₁))]
  · refine ⟨x₂, hx₂, y₂, hy₂, hne₂, ?_, ?_⟩
    · rw [hterm_min, hfx₂, inf_of_le_right hle, inf_of_le_right (hle.trans (Finset.inf_le hx₂))]
    · rw [hterm_min, hfy₂, inf_of_le_right hle, inf_of_le_right (hle.trans (Finset.inf_le hy₂))]

end SupportSetsAndSol

/-! ### 2. Vanishing-order solutions (`prop:equaltozerosols`) -/

section ZeroOrderSolutions

theorem shift_nat_exists (a : ℕ) (i : ℕ) (h : ∀ m < i, a ≠ m • (1 : ℕ)) :
    ∃ g : ℕ, g + i • (1 : ℕ) = a := by
  have hle : i ≤ a := by
    by_contra hlt
    exact h a (lt_of_not_ge hlt) (by simp)
  exact ⟨a - i, by simp [Nat.sub_add_cancel hle]⟩

theorem shift_int_exists (a : ℤ) (i : ℕ) (_ : ∀ m < i, a ≠ m • (1 : ℤ)) :
    ∃ g : ℤ, g + i • (1 : ℤ) = a :=
  ⟨a - i • (1 : ℤ), sub_add_cancel a _⟩

theorem shift_real_exists (a : ℝ) (i : ℕ) (_ : ∀ m < i, a ≠ m • (1 : ℝ)) :
    ∃ g : ℝ, g + i • (1 : ℝ) = a :=
  ⟨a - i • (1 : ℝ), sub_add_cancel a _⟩

/-- `tropDeriv^[i] φ = 0` holds if and only if `supp(φ)` consists exclusively of natural
numbers `< i`. -/
theorem iterate_tropDeriv_eq_zero_iff {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ]
    (hshift : ∀ (a : Γ) (i : ℕ), (∀ m < i, a ≠ m • (1 : Γ)) → ∃ g : Γ, g + i • (1 : Γ) = a)
    (φ : HahnSeries Γ BoolSemifield) (i : ℕ) :
    tropDeriv^[i] φ = 0 ↔ φ.support ⊆ (fun n : ℕ ↦ n • (1 : Γ)) '' Set.Iio i := by
  rw [← support_eq_empty_iff]
  constructor
  · intro hempty a ha
    by_contra hnot
    have hex : ∀ m < i, a ≠ m • (1 : Γ) := fun m hm hEq ↦ hnot ⟨m, hm, hEq.symm⟩
    obtain ⟨g, hg⟩ := hshift a i hex
    have hmem : g ∈ (tropDeriv^[i] φ).support :=
      (mem_support_iterate_tropDeriv φ i g).mpr ⟨hg.symm ▸ ha, fun m hm ↦ hg.symm ▸ hex m hm⟩
    rw [hempty] at hmem; exact hmem
  · intro hsub
    ext g; simp only [Set.mem_empty_iff_false, iff_false]
    intro hg
    obtain ⟨hmem, hne⟩ := (mem_support_iterate_tropDeriv φ i g).mp hg
    obtain ⟨m, hm, hEq⟩ := hsub hmem
    exact hne m hm hEq.symm

/-- Sharp repair of `prop:equaltozerosols` (`GLV.tex:312-318`): `ord_t(P(φ)) = ∞` if and only if
every exponent in `supp(φ)` is a natural number `< min_{M ∈ S} ord(M)`. -/
theorem otdeInfOrd_eq_top_iff {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [One Γ]
    (hshift : ∀ (a : Γ) (i : ℕ), (∀ m < i, a ≠ m • (1 : Γ)) → ∃ g : Γ, g + i • (1 : Γ) = a)
    (toReal : Γ →+ ℝ) {S : SupportSet} (P : S.monomials → ℤ)
    (φ : HahnSeries Γ BoolSemifield) :
    otdeInfOrd toReal P φ = ⊤ ↔
      φ.support ⊆ (fun n : ℕ ↦ n • (1 : Γ)) '' Set.Iio S.minOrder := by
  have hterm_top : ∀ M : S.monomials,
      otdeTermOrd toReal P φ M = ⊤ ↔ diffMonomialEval M.1 φ = 0 := by
    intro M
    simp only [otdeTermOrd_apply]
    constructor
    · intro h
      have hmap : WithTop.map toReal (diffMonomialEval M.1 φ).orderTop = ⊤ := by
        cases hord : (diffMonomialEval M.1 φ).orderTop with
        | top => rw [WithTop.map_top]
        | coe x =>
          rw [hord, WithTop.map_coe, ← WithTop.coe_add] at h
          exact absurd h WithTop.coe_ne_top
      have hord_top : (diffMonomialEval M.1 φ).orderTop = ⊤ := by
        cases hord : (diffMonomialEval M.1 φ).orderTop with
        | top => rfl
        | coe x => rw [hord, WithTop.map_coe] at hmap; exact absurd hmap WithTop.coe_ne_top
      exact HahnSeries.orderTop_eq_top.mp hord_top
    · intro h0; simp [h0]
  have heval_zero : ∀ M ∈ S.monomials,
      diffMonomialEval M φ = 0 ↔
        φ.support ⊆ (fun n : ℕ ↦ n • (1 : Γ)) '' Set.Iio (diffOrder M) := by
    intro M hM
    rw [← orderTop_eq_top, orderTop_diffMonomialEval]
    have hM0 : M ≠ 0 := fun h0 ↦ S.zero_notMem (h0 ▸ hM)
    constructor
    · intro hsum
      have hex : ∃ i ∈ M.support, (tropDeriv^[i] φ).orderTop = ⊤ := by
        by_contra hnone; push Not at hnone
        have hsum_ne : (M.sum fun i m ↦ m • (tropDeriv^[i] φ).orderTop) ≠ ⊤ := by
          rw [Finsupp.sum]
          refine Finset.sum_induction (fun i ↦ M i • (tropDeriv^[i] φ).orderTop) (· ≠ ⊤)
            (fun a b ha hb ↦ WithTop.add_ne_top.mpr ⟨ha, hb⟩) WithTop.coe_ne_top fun i hi ↦ ?_
          have hord := hnone i hi
          cases hx : (tropDeriv^[i] φ).orderTop with
          | top => exact absurd hx hord
          | coe g =>
            have hns : ∀ n : ℕ, n • (g : WithTop Γ) = ((n • g : Γ) : WithTop Γ) := fun n ↦ by
              induction n with
              | zero => simp
              | succ n ih => rw [succ_nsmul, succ_nsmul, ih, ← WithTop.coe_add]
            rw [hns (M i)]; exact WithTop.coe_ne_top
        exact hsum_ne hsum
      obtain ⟨i, hi, hit⟩ := hex
      have hsub := (iterate_tropDeriv_eq_zero_iff hshift φ i).mp
        (HahnSeries.orderTop_eq_top.mp hit)
      have hil : i ≤ diffOrder M :=
        le_diffOrder_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      exact hsub.trans (Set.image_mono (Set.Iio_subset_Iio hil))
    · intro hsub
      have hmax_mem : diffOrder M ∈ M.support := diffOrder_mem_support hM0
      have hzero_max : tropDeriv^[diffOrder M] φ = 0 :=
        (iterate_tropDeriv_eq_zero_iff hshift φ (diffOrder M)).mpr hsub
      have hm_pos : 0 < M (diffOrder M) :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmax_mem)
      have hterm_top' : M (diffOrder M) • (tropDeriv^[diffOrder M] φ).orderTop = ⊤ := by
        rw [HahnSeries.orderTop_eq_top.mpr hzero_max]
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        rw [hk, succ_nsmul]; simp
      rw [Finsupp.sum, ← Finset.add_sum_erase M.support _ hmax_mem, hterm_top']
      simp
  rw [otdeInfOrd_def]
  constructor
  · intro htop
    obtain ⟨M₀, hM₀, hord₀⟩ := S.exists_eq_minOrder
    have hM₀_top : otdeTermOrd toReal P φ ⟨M₀, hM₀⟩ = ⊤ :=
      top_unique (htop ▸ Finset.inf_le (Finset.mem_attach _ ⟨M₀, hM₀⟩))
    rw [hterm_top, heval_zero M₀ hM₀, hord₀] at hM₀_top
    exact hM₀_top
  · intro hsub
    refine top_unique (Finset.le_inf fun M _ ↦ ?_)
    exact le_of_eq ((hterm_top M).mpr ((heval_zero M.1 M.2).mpr
      (hsub.trans (Set.image_mono (Set.Iio_subset_Iio (S.minOrder_le M.2)))))).symm

/-- Specialization of `otdeInfOrd_eq_top_iff` to formal power series `Γ = ℕ`:
`ord_t(P(φ)) = ∞` iff `supp(φ) ⊆ [0, S.minOrder - 1]`. -/
theorem otdeInfOrd_eq_top_iff_nat {S : SupportSet} (P : S.monomials → ℤ)
    (φ : HahnSeries ℕ BoolSemifield) :
    otdeInfOrd (Nat.castAddMonoidHom ℝ) P φ = ⊤ ↔ φ.support ⊆ Set.Iio S.minOrder := by
  have h := otdeInfOrd_eq_top_iff shift_nat_exists (Nat.castAddMonoidHom ℝ) P φ
  simpa using h

end ZeroOrderSolutions

end Papers.arxiv_2606_21829
