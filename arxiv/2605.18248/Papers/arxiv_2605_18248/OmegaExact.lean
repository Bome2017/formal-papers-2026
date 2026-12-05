module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rabinovich, "Decidability of MSO
   Reparameterization over Countable Chains", arXiv:2605.18248,
   https://arxiv.org/abs/2605.18248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18248.TypeOps
import Mathlib.Tactic.Linarith

/-!
# Generalized-Sum Combinators and Inductive Exactness Step for `ω`-Powers

This module provides reusable `OrderIso`/`ChainEquiv` combinators for generalized sums
`Chain.sigmaSum` (nested sums, reindexing, downward-closed predicate splits, and singleton index
collapsing) and proves the rank-induction step `omegaStep_exact` for `omegaType`.

## Main definitions

- `Papers.arxiv_2605_18248.liftSetsFinPow`, `liftSetsOmega`, `liftSetsOmegaStar`,
  `liftSetsShuffle`: lifted set-variable assignments on `finPow`, `omegaPow`, `omegaStarPow`, and
  `shuffle` chains.
- `Papers.arxiv_2605_18248.IsConvex`, `hasMinB`, `hasMaxB`: convexity and endpoint flags.

## Main results

- `Papers.arxiv_2605_18248.chainType_sigmaSum_splitPred`: splitting a generalized sum along a
  downward-closed predicate on the index order computes `addType`.
- `Papers.arxiv_2605_18248.chainType_sigmaSum_sigma`: associativity of `Chain.sigmaSum`.
- `Papers.arxiv_2605_18248.chainType_sigmaSum_reindex`: invariance under index order-isomorphism.
- `Papers.arxiv_2605_18248.chainType_sigmaSum_of_sumSigma`,
  `Papers.arxiv_2605_18248.chainType_sigmaSum_of_sigmaSum`: fused reindex-split-associate lemmas.
- `Papers.arxiv_2605_18248.mem_snoc_last`, `Papers.arxiv_2605_18248.mem_snoc_castSucc`:
  set-membership helpers for `Fin.snoc` assignments across generalized sums.
- `Papers.arxiv_2605_18248.omegaStep_exact`: inductive rank step for `omegaType`.

## References

- H. Läuchli and J. Leonard, *On the elementary theory of linear order*, Fundamenta Mathematicae
  59 (1966), 109–116.
- S. Shelah, *The monadic theory of order*, Annals of Mathematics 102(3) (1975), 379–419.
- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

/-! ### Lifted Set Assignments and General Order/Chain Combinators -/

/-- Lift set parameters `V` on `M` uniformly across `M.finPow m`. -/
@[expose]
def liftSetsFinPow {k n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier) (m : ℕ) :
    Fin n → Set (M.finPow m).carrier :=
  fun j => { p | (ofLex p).2 ∈ V j }

/-- Lift set parameters `V` on `M` uniformly across `M.omegaPow`. -/
@[expose]
def liftSetsOmega {k n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier) :
    Fin n → Set M.omegaPow.carrier :=
  fun j => { p | (ofLex p).2 ∈ V j }

/-- Lift set parameters `V` on `M` uniformly across `M.omegaStarPow`. -/
@[expose]
def liftSetsOmegaStar {k n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier) :
    Fin n → Set M.omegaStarPow.carrier :=
  fun j => { p | (ofLex p).2 ∈ V j }

/-- Lift set parameters `VF` on `F : Fin m → Chain k` across `Chain.shuffle hm F`. -/
@[expose]
def liftSetsShuffle {k m n : ℕ} (hm : 0 < m) (F : Fin m → Chain.{0} k)
    (VF : ∀ j : Fin m, Fin n → Set (F j).carrier) :
    Fin n → Set (Chain.shuffle hm F).carrier :=
  fun i => { p | (ofLex p).2 ∈ VF (denseRatColor hm (ofLex p).1) i }

/-- Characterization of strict order on lexicographic dependent sums `Σₗ i, α i`. -/
theorem sigmaLex_lt_iff {ι : Type*} [LinearOrder ι] {α : ι → Type*} [∀ i, LinearOrder (α i)]
    {x y : Σₗ i : ι, α i} :
    x < y ↔ (ofLex x).1 < (ofLex y).1 ∨
      ∃ h : (ofLex x).1 = (ofLex y).1, cast (congrArg α h) (ofLex x).2 < (ofLex y).2 := by
  obtain ⟨⟨i₁, a₁⟩, rfl⟩ := toLex.surjective x
  obtain ⟨⟨i₂, a₂⟩, rfl⟩ := toLex.surjective y
  constructor
  · intro h
    cases h with
    | left _ _ hlt => exact Or.inl hlt
    | right _ _ hlt => exact Or.inr ⟨rfl, hlt⟩
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact Sigma.Lex.left _ _ hlt
    · simp only [ofLex_toLex] at heq hlt
      subst heq
      exact Sigma.Lex.right _ _ hlt

/-- Strict order on `toLex ⟨i₁, a₁⟩ < toLex ⟨i₂, a₂⟩` without `ofLex` wrappers. -/
theorem sigmaLex_toLex_lt_iff {ι : Type*} [LinearOrder ι] {α : ι → Type*}
    [∀ i, LinearOrder (α i)] {i₁ i₂ : ι} {a₁ : α i₁} {a₂ : α i₂} :
    (toLex (⟨i₁, a₁⟩ : Σ i, α i) : Σₗ i, α i) < toLex ⟨i₂, a₂⟩ ↔
      i₁ < i₂ ∨ ∃ h : i₁ = i₂, cast (congrArg α h) a₁ < a₂ :=
  sigmaLex_lt_iff

/-- Characterization of strict order on non-dependent lexicographic sums `Σₗ _ : ι, β`. -/
theorem sigmaLex_const_lt_iff {ι β : Type*} [LinearOrder ι] [LinearOrder β]
    {x y : Σₗ _ : ι, β} :
    x < y ↔ (ofLex x).1 < (ofLex y).1 ∨
      ((ofLex x).1 = (ofLex y).1 ∧ (ofLex x).2 < (ofLex y).2) := by
  obtain ⟨⟨i₁, a₁⟩, rfl⟩ := toLex.surjective x
  obtain ⟨⟨i₂, a₂⟩, rfl⟩ := toLex.surjective y
  constructor
  · intro h
    cases h with
    | left _ _ hlt => exact Or.inl hlt
    | right _ _ hlt => exact Or.inr ⟨rfl, hlt⟩
  · rintro (hlt | ⟨heq, hlt⟩)
    · exact Sigma.Lex.left _ _ hlt
    · simp only [ofLex_toLex] at heq hlt
      subst heq
      exact Sigma.Lex.right _ _ hlt

theorem mem_snoc_last {α : Type*} {n : ℕ} (f : Fin n → Set α) (S : Set α) (x : α) :
    x ∈ Fin.snoc (α := fun _ => Set α) f S (Fin.last n) ↔ x ∈ S := by
  simp

theorem mem_snoc_castSucc {α : Type*} {n : ℕ} (f : Fin n → Set α) (S : Set α)
    (j : Fin n) (x : α) :
    x ∈ Fin.snoc (α := fun _ => Set α) f S j.castSucc ↔ x ∈ f j := by
  simp

/-- Build an `OrderIso` from a strictly monotone surjective map between linear orders. -/
@[expose]
noncomputable def orderIsoOfStrictMonoSurj {α β : Type*} [LinearOrder α] [LinearOrder β]
    (g : α → β) (hMono : StrictMono g) (hSurj : Function.Surjective g) : α ≃o β :=
  OrderIso.ofRelIsoLT
    { toEquiv := Equiv.ofBijective g ⟨hMono.injective, hSurj⟩
      map_rel_iff' := hMono.lt_iff_lt }

@[simp]
theorem orderIsoOfStrictMonoSurj_apply {α β : Type*} [LinearOrder α] [LinearOrder β]
    (g : α → β) (hMono : StrictMono g) (hSurj : Function.Surjective g) (a : α) :
    orderIsoOfStrictMonoSurj g hMono hSurj a = g a := by
  rfl

/-- Build a `ChainEquiv` from a strictly monotone surjective label-preserving map. -/
@[expose]
noncomputable def chainEquivOfStrictMonoSurj {k : ℕ} {A B : Chain.{0} k}
    (g : A.carrier → B.carrier) (hMono : StrictMono g) (hSurj : Function.Surjective g)
    (hPred : ∀ p a, B.pred p (g a) ↔ A.pred p a) : ChainEquiv A B where
  toOrderIso := orderIsoOfStrictMonoSurj g hMono hSurj
  map_pred := hPred

@[simp]
theorem chainEquivOfStrictMonoSurj_apply {k : ℕ} {A B : Chain.{0} k}
    (g : A.carrier → B.carrier) (hMono : StrictMono g) (hSurj : Function.Surjective g)
    (hPred : ∀ p a, B.pred p (g a) ↔ A.pred p a) (a : A.carrier) :
    (chainEquivOfStrictMonoSurj g hMono hSurj hPred).toOrderIso a = g a := by
  rfl

/-- Pull back a `ChainEquiv` along `chainType` without needing to mention `invFun`. -/
theorem chainType_eq_of_chainEquiv {k r m n : ℕ} {A B : Chain.{0} k}
    (e : ChainEquiv A B) (v : Fin m → A.carrier) (VB : Fin n → Set B.carrier) :
    chainType r B (e.toOrderIso ∘ v) VB =
      chainType r A v (fun j => e.toOrderIso ⁻¹' VB j) := by
  rw [← chainType_congr e r v (fun j => e.toOrderIso ⁻¹' VB j)]
  congr 1
  funext j
  ext b
  constructor
  · intro hb
    exact ⟨e.toOrderIso.symm b, by simpa using hb, e.toOrderIso.apply_symm_apply b⟩
  · rintro ⟨a, ha, rfl⟩
    exact ha

/-- Reindexing `Chain.sigmaSum` along an index order-isomorphism preserves `chainType`. -/
theorem chainType_sigmaSum_reindex {k r n : ℕ} {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
    (eIdx : ι ≃o κ) (F : κ → Chain.{0} k) (V : Fin n → Set (Chain.sigmaSum F).carrier) :
    chainType r (Chain.sigmaSum F) Fin.elim0 V =
      chainType r (Chain.sigmaSum (F ∘ eIdx)) Fin.elim0
        (fun j => { p | toLex (⟨eIdx (ofLex p).1, (ofLex p).2⟩ : Σ c, (F c).carrier) ∈ V j }) := by
  let g : (Chain.sigmaSum (F ∘ eIdx)).carrier → (Chain.sigmaSum F).carrier :=
    fun p => toLex ⟨eIdx (ofLex p).1, (ofLex p).2⟩
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨⟨i₁, a₁⟩, rfl⟩ := toLex.surjective x
    obtain ⟨⟨i₂, a₂⟩, rfl⟩ := toLex.surjective y
    have h1 := sigmaLex_toLex_lt_iff.mp hxy
    apply sigmaLex_toLex_lt_iff.mpr
    rcases h1 with hlt | ⟨heq, hlt⟩
    · exact Or.inl (eIdx.strictMono hlt)
    · subst heq
      exact Or.inr ⟨rfl, hlt⟩
  have hSurj : Function.Surjective g := by
    intro y
    obtain ⟨⟨c, b⟩, rfl⟩ := toLex.surjective y
    have hc : c = eIdx (eIdx.symm c) := (eIdx.apply_symm_apply c).symm
    refine ⟨toLex ⟨eIdx.symm c, cast (congrArg (fun u => (F u).carrier) hc) b⟩, ?_⟩
    apply toLex.injective
    refine Sigma.ext (eIdx.apply_symm_apply c) ?_
    exact cast_heq _ b
  let e : ChainEquiv (Chain.sigmaSum (F ∘ eIdx)) (Chain.sigmaSum F) :=
    chainEquivOfStrictMonoSurj g hMono hSurj (fun _ _ => Iff.rfl)
  have h := chainType_eq_of_chainEquiv e (r := r) Fin.elim0 V
  have h0 : (e.toOrderIso ∘ (Fin.elim0 : Fin 0 → _)) = Fin.elim0 := by funext i; exact i.elim0
  rw [h0] at h
  exact h

/-- Associativity of `Chain.sigmaSum` on `chainType`. -/
theorem chainType_sigmaSum_sigma {k r n : ℕ} {κ : Type} [LinearOrder κ]
    {ι : κ → Type} [∀ c, LinearOrder (ι c)]
    (F : (Σₗ c : κ, ι c) → Chain.{0} k)
    (V : Fin n → Set (Chain.sigmaSum F).carrier) :
    chainType r (Chain.sigmaSum F) Fin.elim0 V =
      chainType r
        (Chain.sigmaSum fun c : κ => Chain.sigmaSum fun i : ι c => F (toLex ⟨c, i⟩))
        Fin.elim0
        (fun j => { p |
          toLex (⟨toLex ⟨(ofLex p).1, (ofLex (ofLex p).2).1⟩, (ofLex (ofLex p).2).2⟩ :
            Σ idx, (F idx).carrier) ∈ V j }) := by
  let A := Chain.sigmaSum fun c : κ => Chain.sigmaSum fun i : ι c => F (toLex ⟨c, i⟩)
  let g : A.carrier → (Chain.sigmaSum F).carrier :=
    fun p => toLex ⟨toLex ⟨(ofLex p).1, (ofLex (ofLex p).2).1⟩, (ofLex (ofLex p).2).2⟩
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨⟨c₁, p₁⟩, rfl⟩ := toLex.surjective x
    obtain ⟨⟨c₂, p₂⟩, rfl⟩ := toLex.surjective y
    have h1 := sigmaLex_toLex_lt_iff.mp hxy
    apply sigmaLex_toLex_lt_iff.mpr
    rcases h1 with hlt | ⟨heq, hlt⟩
    · exact Or.inl (sigmaLex_toLex_lt_iff.mpr (Or.inl hlt))
    · subst heq
      obtain ⟨⟨i₁, a₁⟩, rfl⟩ := toLex.surjective p₁
      obtain ⟨⟨i₂, a₂⟩, rfl⟩ := toLex.surjective p₂
      have h2 := sigmaLex_toLex_lt_iff.mp hlt
      rcases h2 with hlt' | ⟨heq', hlt'⟩
      · exact Or.inl (sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hlt'⟩))
      · subst heq'
        exact Or.inr ⟨rfl, hlt'⟩
  have hSurj : Function.Surjective g := by
    intro y
    obtain ⟨⟨ci, a⟩, rfl⟩ := toLex.surjective y
    obtain ⟨⟨c, i⟩, rfl⟩ := toLex.surjective ci
    exact ⟨toLex ⟨c, toLex ⟨i, a⟩⟩, rfl⟩
  let e : ChainEquiv A (Chain.sigmaSum F) :=
    chainEquivOfStrictMonoSurj g hMono hSurj (fun _ _ => Iff.rfl)
  have h := chainType_eq_of_chainEquiv e (r := r) Fin.elim0 V
  have h0 : (e.toOrderIso ∘ (Fin.elim0 : Fin 0 → _)) = Fin.elim0 := by funext i; exact i.elim0
  rw [h0] at h
  exact h

/-- Splitting `Chain.sigmaSum F` along a downward-closed predicate `P : ι → Prop` computes
`addType`. -/
theorem chainType_sigmaSum_splitPred {k r n : ℕ} {ι : Type} [LinearOrder ι]
    (F : ι → Chain.{0} k) (V : Fin n → Set (Chain.sigmaSum F).carrier)
    (P : ι → Prop) (hDown : ∀ x y : ι, x ≤ y → P y → P x) :
    chainType r (Chain.sigmaSum F) Fin.elim0 V =
      addType
        (chainType r (Chain.sigmaSum fun x : { i : ι // P i } => F x.1) Fin.elim0
          (fun j => { p | toLex (⟨(ofLex p).1.1, (ofLex p).2⟩ : Σ i, (F i).carrier) ∈ V j }))
        (chainType r (Chain.sigmaSum fun x : { i : ι // ¬ P i } => F x.1) Fin.elim0
          (fun j => { p | toLex (⟨(ofLex p).1.1, (ofLex p).2⟩ : Σ i, (F i).carrier) ∈ V j })) := by
  let AL := Chain.sigmaSum fun x : { i : ι // P i } => F x.1
  let AR := Chain.sigmaSum fun x : { i : ι // ¬ P i } => F x.1
  let g : (AL.sum AR).carrier → (Chain.sigmaSum F).carrier := fun x =>
    match ofLex x with
    | Sum.inl p => toLex ⟨(ofLex p).1.1, (ofLex p).2⟩
    | Sum.inr p => toLex ⟨(ofLex p).1.1, (ofLex p).2⟩
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨p | p, rfl⟩ := toLex.surjective x <;> obtain ⟨q | q, rfl⟩ := toLex.surjective y
    · obtain ⟨⟨⟨i₁, h₁⟩, a₁⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨⟨i₂, h₂⟩, a₂⟩, rfl⟩ := toLex.surjective q
      have h1 := sigmaLex_toLex_lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp hxy)
      apply sigmaLex_toLex_lt_iff.mpr
      rcases h1 with hlt | ⟨heq, hlt⟩
      · exact Or.inl hlt
      · have hi : i₁ = i₂ := congrArg Subtype.val heq
        subst hi
        exact Or.inr ⟨rfl, hlt⟩
    · apply sigmaLex_lt_iff.mpr
      exact Or.inl (lt_of_not_ge fun hle => (ofLex q).1.2 (hDown _ _ hle (ofLex p).1.2))
    · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr q p))
    · obtain ⟨⟨⟨i₁, h₁⟩, a₁⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨⟨i₂, h₂⟩, a₂⟩, rfl⟩ := toLex.surjective q
      have h1 := sigmaLex_toLex_lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hxy)
      apply sigmaLex_toLex_lt_iff.mpr
      rcases h1 with hlt | ⟨heq, hlt⟩
      · exact Or.inl hlt
      · have hi : i₁ = i₂ := congrArg Subtype.val heq
        subst hi
        exact Or.inr ⟨rfl, hlt⟩
  have hSurj : Function.Surjective g := by
    intro y
    obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective y
    by_cases hi : P i
    · exact ⟨Sum.inlₗ (toLex ⟨⟨i, hi⟩, a⟩), rfl⟩
    · exact ⟨Sum.inrₗ (toLex ⟨⟨i, hi⟩, a⟩), rfl⟩
  have hPred : ∀ p x, (Chain.sigmaSum F).pred p (g x) ↔ (AL.sum AR).pred p x := by
    intro p x
    obtain ⟨q | q, rfl⟩ := toLex.surjective x <;> rfl
  let e : ChainEquiv (AL.sum AR) (Chain.sigmaSum F) :=
    chainEquivOfStrictMonoSurj g hMono hSurj hPred
  have h := chainType_eq_of_chainEquiv e (r := r) Fin.elim0 V
  have h0 : (e.toOrderIso ∘ (Fin.elim0 : Fin 0 → _)) = Fin.elim0 := by funext i; exact i.elim0
  rw [h0] at h
  rw [h, ← chainType_sum r AL AR Fin.elim0 Fin.elim0]
  congr 1
  · funext i; exact i.elim0
  · funext j
    ext x
    obtain ⟨p | p, rfl⟩ := toLex.surjective x
    · constructor
      · intro hx
        exact Or.inl ⟨p, hx, rfl⟩
      · rintro (⟨p', hp', hEq⟩ | ⟨_, _, hEq⟩)
        · have := Sum.inl.inj (toLex.injective hEq)
          subst this
          exact hp'
        · cases toLex.injective hEq
    · constructor
      · intro hx
        exact Or.inr ⟨p, hx, rfl⟩
      · rintro (⟨_, _, hEq⟩ | ⟨p', hp', hEq⟩)
        · cases toLex.injective hEq
        · have := Sum.inr.inj (toLex.injective hEq)
          subst this
          exact hp'

/-- Fused reindex-split-associate for `e : (α ⊕ₗ Σₗ c : κ, β c) ≃o ι` over a constant chain `M`. -/
theorem chainType_sigmaSum_of_sumSigma {k r n : ℕ} {ι α κ : Type} [LinearOrder ι]
    [LinearOrder α] [LinearOrder κ] {β : κ → Type} [∀ c, LinearOrder (β c)]
    (e : (α ⊕ₗ Σₗ c : κ, β c) ≃o ι) (M : Chain.{0} k)
    (V : Fin n → Set (Chain.sigmaSum (fun _ : ι => M)).carrier) :
    chainType r (Chain.sigmaSum (fun _ : ι => M)) Fin.elim0 V =
      addType
        (chainType r (Chain.sigmaSum (fun _ : α => M)) Fin.elim0
          (fun j => { p | toLex (⟨e (Sum.inlₗ (ofLex p).1), (ofLex p).2⟩ :
            Σ _ : ι, M.carrier) ∈ V j }))
        (chainType r (Chain.sigmaSum fun c : κ => Chain.sigmaSum fun _ : β c => M) Fin.elim0
          (fun j => { p | toLex (⟨e (Sum.inrₗ (toLex ⟨(ofLex p).1, (ofLex (ofLex p).2).1⟩)),
            (ofLex (ofLex p).2).2⟩ : Σ _ : ι, M.carrier) ∈ V j })) := by
  let AL := Chain.sigmaSum (fun _ : α => M)
  let AR := Chain.sigmaSum fun c : κ => Chain.sigmaSum fun _ : β c => M
  let g : (AL.sum AR).carrier → (Chain.sigmaSum (fun _ : ι => M)).carrier := fun x =>
    match ofLex x with
    | Sum.inl p => toLex ⟨e (Sum.inlₗ (ofLex p).1), (ofLex p).2⟩
    | Sum.inr p => toLex ⟨e (Sum.inrₗ (toLex ⟨(ofLex p).1, (ofLex (ofLex p).2).1⟩)),
        (ofLex (ofLex p).2).2⟩
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨p | p, rfl⟩ := toLex.surjective x <;> obtain ⟨q | q, rfl⟩ := toLex.surjective y
    · have hpq := sigmaLex_const_lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp hxy)
      apply sigmaLex_const_lt_iff.mpr
      rcases hpq with hlt | ⟨heq, hlt⟩
      · exact Or.inl (e.strictMono (Sum.Lex.inl_lt_inl_iff.mpr hlt))
      · exact Or.inr ⟨congrArg (fun a => e (Sum.inlₗ a)) heq, hlt⟩
    · apply sigmaLex_const_lt_iff.mpr
      exact Or.inl (e.strictMono (Sum.Lex.inl_lt_inr _ _))
    · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr q p))
    · obtain ⟨⟨c₁, p₁⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨c₂, p₂⟩, rfl⟩ := toLex.surjective q
      have hpq := sigmaLex_toLex_lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hxy)
      apply sigmaLex_const_lt_iff.mpr
      rcases hpq with hlt | ⟨heq, hlt⟩
      · exact Or.inl (e.strictMono (Sum.Lex.inr_lt_inr_iff.mpr
          (sigmaLex_toLex_lt_iff.mpr (Or.inl hlt))))
      · subst heq
        obtain ⟨⟨b₁, a₁⟩, rfl⟩ := toLex.surjective p₁
        obtain ⟨⟨b₂, a₂⟩, rfl⟩ := toLex.surjective p₂
        have hpq' := sigmaLex_const_lt_iff.mp hlt
        rcases hpq' with hlt' | ⟨heq', hlt'⟩
        · exact Or.inl (e.strictMono (Sum.Lex.inr_lt_inr_iff.mpr
            (sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hlt'⟩))))
        · simp only at heq' hlt'
          subst heq'
          exact Or.inr ⟨rfl, hlt'⟩
  have hSurj : Function.Surjective g := by
    intro y
    obtain ⟨⟨idx, a⟩, rfl⟩ := toLex.surjective y
    obtain ⟨a₀ | cb, hEq⟩ := toLex.surjective (e.symm idx)
    · refine ⟨Sum.inlₗ (toLex ⟨a₀, a⟩), ?_⟩
      change toLex (⟨e (Sum.inlₗ a₀), a⟩ : Σ _ : ι, M.carrier) = toLex ⟨idx, a⟩
      have h1 : e (Sum.inlₗ a₀) = idx := (congrArg e hEq).trans (e.apply_symm_apply idx)
      rw [h1]
    · obtain ⟨⟨c, b⟩, rfl⟩ := toLex.surjective cb
      refine ⟨Sum.inrₗ (toLex ⟨c, toLex ⟨b, a⟩⟩), ?_⟩
      change toLex (⟨e (Sum.inrₗ (toLex ⟨c, b⟩)), a⟩ : Σ _ : ι, M.carrier) = toLex ⟨idx, a⟩
      have h1 : e (Sum.inrₗ (toLex ⟨c, b⟩)) = idx :=
        (congrArg e hEq).trans (e.apply_symm_apply idx)
      rw [h1]
  have hPred : ∀ p x, (Chain.sigmaSum (fun _ : ι => M)).pred p (g x) ↔ (AL.sum AR).pred p x := by
    intro p x
    obtain ⟨q | q, rfl⟩ := toLex.surjective x <;> rfl
  let eqv : ChainEquiv (AL.sum AR) (Chain.sigmaSum (fun _ : ι => M)) :=
    chainEquivOfStrictMonoSurj g hMono hSurj hPred
  have h := chainType_eq_of_chainEquiv eqv (r := r) Fin.elim0 V
  have h0 : (eqv.toOrderIso ∘ (Fin.elim0 : Fin 0 → _)) = Fin.elim0 := by funext i; exact i.elim0
  rw [h0] at h
  rw [h, ← chainType_sum r AL AR Fin.elim0 Fin.elim0]
  congr 1
  · funext i; exact i.elim0
  · funext j
    ext x
    obtain ⟨p | p, rfl⟩ := toLex.surjective x
    · constructor
      · intro hx; exact Or.inl ⟨p, hx, rfl⟩
      · rintro (⟨p', hp', hEq⟩ | ⟨_, _, hEq⟩)
        · have := Sum.inl.inj (toLex.injective hEq); subst this; exact hp'
        · cases toLex.injective hEq
    · constructor
      · intro hx; exact Or.inr ⟨p, hx, rfl⟩
      · rintro (⟨_, _, hEq⟩ | ⟨p', hp', hEq⟩)
        · cases toLex.injective hEq
        · have := Sum.inr.inj (toLex.injective hEq); subst this; exact hp'

/-- Fused reindex-split-associate for `e : ((Σₗ c : κ, β c) ⊕ₗ α) ≃o ι` over a constant
chain `M`. -/
theorem chainType_sigmaSum_of_sigmaSum {k r n : ℕ} {ι α κ : Type} [LinearOrder ι]
    [LinearOrder α] [LinearOrder κ] {β : κ → Type} [∀ c, LinearOrder (β c)]
    (e : ((Σₗ c : κ, β c) ⊕ₗ α) ≃o ι) (M : Chain.{0} k)
    (V : Fin n → Set (Chain.sigmaSum (fun _ : ι => M)).carrier) :
    chainType r (Chain.sigmaSum (fun _ : ι => M)) Fin.elim0 V =
      addType
        (chainType r (Chain.sigmaSum fun c : κ => Chain.sigmaSum fun _ : β c => M) Fin.elim0
          (fun j => { p | toLex (⟨e (Sum.inlₗ (toLex ⟨(ofLex p).1, (ofLex (ofLex p).2).1⟩)),
            (ofLex (ofLex p).2).2⟩ : Σ _ : ι, M.carrier) ∈ V j }))
        (chainType r (Chain.sigmaSum (fun _ : α => M)) Fin.elim0
          (fun j => { p | toLex (⟨e (Sum.inrₗ (ofLex p).1), (ofLex p).2⟩ :
            Σ _ : ι, M.carrier) ∈ V j })) := by
  let AL := Chain.sigmaSum fun c : κ => Chain.sigmaSum fun _ : β c => M
  let AR := Chain.sigmaSum (fun _ : α => M)
  let g : (AL.sum AR).carrier → (Chain.sigmaSum (fun _ : ι => M)).carrier := fun x =>
    match ofLex x with
    | Sum.inl p => toLex ⟨e (Sum.inlₗ (toLex ⟨(ofLex p).1, (ofLex (ofLex p).2).1⟩)),
        (ofLex (ofLex p).2).2⟩
    | Sum.inr p => toLex ⟨e (Sum.inrₗ (ofLex p).1), (ofLex p).2⟩
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨p | p, rfl⟩ := toLex.surjective x <;> obtain ⟨q | q, rfl⟩ := toLex.surjective y
    · obtain ⟨⟨c₁, p₁⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨c₂, p₂⟩, rfl⟩ := toLex.surjective q
      have hpq := sigmaLex_toLex_lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp hxy)
      apply sigmaLex_const_lt_iff.mpr
      rcases hpq with hlt | ⟨heq, hlt⟩
      · exact Or.inl (e.strictMono (Sum.Lex.inl_lt_inl_iff.mpr
          (sigmaLex_toLex_lt_iff.mpr (Or.inl hlt))))
      · subst heq
        obtain ⟨⟨b₁, a₁⟩, rfl⟩ := toLex.surjective p₁
        obtain ⟨⟨b₂, a₂⟩, rfl⟩ := toLex.surjective p₂
        have hpq' := sigmaLex_const_lt_iff.mp hlt
        rcases hpq' with hlt' | ⟨heq', hlt'⟩
        · exact Or.inl (e.strictMono (Sum.Lex.inl_lt_inl_iff.mpr
            (sigmaLex_toLex_lt_iff.mpr (Or.inr ⟨rfl, hlt'⟩))))
        · simp only at heq' hlt'
          subst heq'
          exact Or.inr ⟨rfl, hlt'⟩
    · apply sigmaLex_const_lt_iff.mpr
      exact Or.inl (e.strictMono (Sum.Lex.inl_lt_inr _ _))
    · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr q p))
    · have hpq := sigmaLex_const_lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hxy)
      apply sigmaLex_const_lt_iff.mpr
      rcases hpq with hlt | ⟨heq, hlt⟩
      · exact Or.inl (e.strictMono (Sum.Lex.inr_lt_inr_iff.mpr hlt))
      · exact Or.inr ⟨congrArg (fun a => e (Sum.inrₗ a)) heq, hlt⟩
  have hSurj : Function.Surjective g := by
    intro y
    obtain ⟨⟨idx, a⟩, rfl⟩ := toLex.surjective y
    obtain ⟨cb | a₀, hEq⟩ := toLex.surjective (e.symm idx)
    · obtain ⟨⟨c, b⟩, rfl⟩ := toLex.surjective cb
      refine ⟨Sum.inlₗ (toLex ⟨c, toLex ⟨b, a⟩⟩), ?_⟩
      change toLex (⟨e (Sum.inlₗ (toLex ⟨c, b⟩)), a⟩ : Σ _ : ι, M.carrier) = toLex ⟨idx, a⟩
      have h1 : e (Sum.inlₗ (toLex ⟨c, b⟩)) = idx :=
        (congrArg e hEq).trans (e.apply_symm_apply idx)
      rw [h1]
    · refine ⟨Sum.inrₗ (toLex ⟨a₀, a⟩), ?_⟩
      change toLex (⟨e (Sum.inrₗ a₀), a⟩ : Σ _ : ι, M.carrier) = toLex ⟨idx, a⟩
      have h1 : e (Sum.inrₗ a₀) = idx := (congrArg e hEq).trans (e.apply_symm_apply idx)
      rw [h1]
  have hPred : ∀ p x, (Chain.sigmaSum (fun _ : ι => M)).pred p (g x) ↔ (AL.sum AR).pred p x := by
    intro p x
    obtain ⟨q | q, rfl⟩ := toLex.surjective x <;> rfl
  let eqv : ChainEquiv (AL.sum AR) (Chain.sigmaSum (fun _ : ι => M)) :=
    chainEquivOfStrictMonoSurj g hMono hSurj hPred
  have h := chainType_eq_of_chainEquiv eqv (r := r) Fin.elim0 V
  have h0 : (eqv.toOrderIso ∘ (Fin.elim0 : Fin 0 → _)) = Fin.elim0 := by funext i; exact i.elim0
  rw [h0] at h
  rw [h, ← chainType_sum r AL AR Fin.elim0 Fin.elim0]
  congr 1
  · funext i; exact i.elim0
  · funext j
    ext x
    obtain ⟨p | p, rfl⟩ := toLex.surjective x
    · constructor
      · intro hx; exact Or.inl ⟨p, hx, rfl⟩
      · rintro (⟨p', hp', hEq⟩ | ⟨_, _, hEq⟩)
        · have := Sum.inl.inj (toLex.injective hEq); subst this; exact hp'
        · cases toLex.injective hEq
    · constructor
      · intro hx; exact Or.inr ⟨p, hx, rfl⟩
      · rintro (⟨_, _, hEq⟩ | ⟨p', hp', hEq⟩)
        · cases toLex.injective hEq
        · have := Sum.inr.inj (toLex.injective hEq); subst this; exact hp'

/-- Collapsing a singleton index `ι` (with unique element `i₀`) inside `Chain.sigmaSum`. -/
theorem chainType_sigmaSum_unique {k r n : ℕ} {ι : Type} [LinearOrder ι] (i₀ : ι)
    (hUniq : ∀ i : ι, i = i₀) (F : ι → Chain.{0} k)
    (V : Fin n → Set (Chain.sigmaSum F).carrier) :
    chainType r (Chain.sigmaSum F) Fin.elim0 V =
      chainType r (F i₀) Fin.elim0
        (fun j => { a : (F i₀).carrier | toLex (⟨i₀, a⟩ : Σ idx, (F idx).carrier) ∈ V j }) := by
  let g : (F i₀).carrier → (Chain.sigmaSum F).carrier := fun a => toLex ⟨i₀, a⟩
  have hMono : StrictMono g := fun _ _ hab => sigmaLex_lt_iff.mpr (Or.inr ⟨rfl, hab⟩)
  have hSurj : Function.Surjective g := by
    intro y
    obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective y
    have hi : i = i₀ := hUniq i
    subst hi
    exact ⟨a, rfl⟩
  let e : ChainEquiv (F i₀) (Chain.sigmaSum F) :=
    chainEquivOfStrictMonoSurj g hMono hSurj (fun _ _ => Iff.rfl)
  have h := chainType_eq_of_chainEquiv e (r := r) Fin.elim0 V
  have h0 : (e.toOrderIso ∘ (Fin.elim0 : Fin 0 → _)) = Fin.elim0 := by funext i; exact i.elim0
  rw [h0] at h
  exact h

/-- `finPowType (chainType r M Fin.elim0 V) 1 = chainType r M Fin.elim0 V`. -/
theorem finPowType_one_realized {k r n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier) :
    finPowType (chainType r M Fin.elim0 V) 1 = chainType r M Fin.elim0 V := by
  have h1 := chainType_finPow (r := r) M V 1
  have h2 := chainType_sigmaSum_unique (r := r) (i₀ := (0 : Fin 1)) (fun i => Fin.ext (by omega))
    (fun _ : Fin 1 => M) (liftSetsFinPow M V 1)
  exact h1.symm.trans h2

/-- Convexity of a subset of a linear order. -/
@[expose]
def IsConvex {α : Type*} [LinearOrder α] (J : Set α) : Prop :=
  ∀ ⦃a b c : α⦄, a ∈ J → b ∈ J → a ≤ c → c ≤ b → c ∈ J

/-- Classical Boolean flag recording whether a subset `J` of a linear order has a minimum. -/
noncomputable def hasMinB {α : Type*} [LinearOrder α] (J : Set α) : Bool := by
  classical
  exact decide (∃ a ∈ J, ∀ x ∈ J, a ≤ x)

/-- Classical Boolean flag recording whether a subset `J` of a linear order has a maximum. -/
noncomputable def hasMaxB {α : Type*} [LinearOrder α] (J : Set α) : Bool := by
  classical
  exact decide (∃ b ∈ J, ∀ x ∈ J, x ≤ b)

theorem hasMinB_eq_true_iff {α : Type*} [LinearOrder α] {J : Set α} :
    hasMinB J = true ↔ ∃ a ∈ J, ∀ x ∈ J, a ≤ x := by
  classical
  simp [hasMinB]

theorem hasMaxB_eq_true_iff {α : Type*} [LinearOrder α] {J : Set α} :
    hasMaxB J = true ↔ ∃ b ∈ J, ∀ x ∈ J, x ≤ b := by
  classical
  simp [hasMaxB]

/-! ### `finPow` Realizations for `plusClosure` and `starClosure` -/

theorem finPow_so_mem_plusClosure {k r n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier) :
    ∀ (m : ℕ) (S : Set (M.finPow (m + 1)).carrier),
      chainType r (M.finPow (m + 1)) Fin.elim0 (Fin.snoc (liftSetsFinPow M V (m + 1)) S) ∈
        plusClosure (chainType (r + 1) M Fin.elim0 V).2.2
  | 0, S => by
      have h1 : chainType r (M.finPow 1) Fin.elim0 (Fin.snoc (liftSetsFinPow M V 1) S) =
          chainType r M Fin.elim0 (Fin.snoc V
            { a : M.carrier | toLex (⟨(0 : Fin 1), a⟩ : Σ _ : Fin 1, M.carrier) ∈ S }) := by
        refine (chainType_sigmaSum_unique (r := r) (i₀ := (0 : Fin 1))
          (fun i => Fin.ext (by omega)) (fun _ : Fin 1 => M)
          (Fin.snoc (liftSetsFinPow M V 1) S)).trans ?_
        congr 1
        funext j
        refine Fin.lastCases ?_ ?_ j
        · ext a
          exact (mem_snoc_last (liftSetsFinPow M V 1) S _).trans
            (mem_snoc_last V
              { a : M.carrier | toLex (⟨(0 : Fin 1), a⟩ : Σ _ : Fin 1, M.carrier) ∈ S } a).symm
        · intro j₀; ext a
          exact (mem_snoc_castSucc (liftSetsFinPow M V 1) S j₀ _).trans
            (mem_snoc_castSucc V _ j₀ a).symm
      rw [h1]
      exact subset_plusClosure _ ((mem_chainType_soSet _ _ _ _).mpr ⟨_, rfl⟩)
  | m + 1, S => by
      let S' : Set (M.finPow (m + 1)).carrier :=
        { p | toLex (⟨(ofLex p).1.castSucc, (ofLex p).2⟩ : Σ _ : Fin (m + 2), M.carrier) ∈ S }
      let SL : Set M.carrier :=
        { a | toLex (⟨Fin.last (m + 1), a⟩ : Σ _ : Fin (m + 2), M.carrier) ∈ S }
      have hSplitEq :
          chainType r (M.finPow (m + 2)) Fin.elim0 (Fin.snoc (liftSetsFinPow M V (m + 2)) S) =
            addType
              (chainType r (M.finPow (m + 1)) Fin.elim0 (Fin.snoc (liftSetsFinPow M V (m + 1)) S'))
              (chainType r M Fin.elim0 (Fin.snoc V SL)) := by
        let Vfull : Fin (n + 1) → Set (Chain.sigmaSum (fun _ : Fin (m + 2) => M)).carrier :=
          Fin.snoc (liftSetsFinPow M V (m + 2)) S
        have hS := chainType_sigmaSum_splitPred (r := r) (fun _ : Fin (m + 2) => M) Vfull
          (fun i : Fin (m + 2) => i.1 < m + 1) (fun x y hxy hy => lt_of_le_of_lt hxy hy)
        let eL : Fin (m + 1) ≃o { i : Fin (m + 2) // i.1 < m + 1 } :=
          orderIsoOfStrictMonoSurj (fun i => ⟨i.castSucc, i.2⟩)
            (fun _ _ h => h) (fun ⟨i, hi⟩ => ⟨⟨i.1, hi⟩, Subtype.ext (Fin.ext rfl)⟩)
        have hL := chainType_sigmaSum_reindex (r := r) eL (fun _ => M)
          (fun j => { p | toLex (⟨(ofLex p).1.1, (ofLex p).2⟩ :
            Σ _ : Fin (m + 2), M.carrier) ∈ Vfull j })
        have hR := chainType_sigmaSum_unique (r := r)
          (i₀ := (⟨Fin.last (m + 1), by simp⟩ : { i : Fin (m + 2) // ¬ i.1 < m + 1 }))
          (fun ⟨i, hi⟩ => Subtype.ext (Fin.ext (by simp; omega))) (fun _ => M)
          (fun j => { p | toLex (⟨(ofLex p).1.1, (ofLex p).2⟩ :
            Σ _ : Fin (m + 2), M.carrier) ∈ Vfull j })
        refine hS.trans ?_
        rw [hL, hR]
        congr 1
        · congr 1
          funext j
          refine Fin.lastCases ?_ ?_ j
          · ext p
            exact (mem_snoc_last (liftSetsFinPow M V (m + 2)) S _).trans
              (mem_snoc_last (liftSetsFinPow M V (m + 1)) S' _).symm
          · intro j₀; ext p
            exact (mem_snoc_castSucc (liftSetsFinPow M V (m + 2)) S j₀ _).trans
              (mem_snoc_castSucc (liftSetsFinPow M V (m + 1)) S' j₀ _).symm
        · congr 1
          funext j
          refine Fin.lastCases ?_ ?_ j
          · ext a
            exact (mem_snoc_last (liftSetsFinPow M V (m + 2)) S _).trans
              (mem_snoc_last V SL _).symm
          · intro j₀; ext a
            exact (mem_snoc_castSucc (liftSetsFinPow M V (m + 2)) S j₀ _).trans
              (mem_snoc_castSucc V SL j₀ _).symm
      rw [hSplitEq]
      exact addType_mem_plusClosure (finPow_so_mem_plusClosure M V m S')
        (subset_plusClosure _ ((mem_chainType_soSet _ _ _ _).mpr ⟨SL, rfl⟩))

theorem finPow_so_mem_starClosure {k r n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier)
    (m : ℕ) (S : Set (M.finPow m).carrier) :
    chainType r (M.finPow m) Fin.elim0 (Fin.snoc (liftSetsFinPow M V m) S) ∈
      starClosure (chainType (r + 1) M Fin.elim0 V).2.2 := by
  cases m with
  | zero =>
    have hEmp : ChainEquiv (Chain.empty k) (M.finPow 0) :=
      chainEquivOfStrictMonoSurj (fun e => e.elim) (fun e => e.elim)
        (fun p => (ofLex p).1.elim0) (fun _ e => e.elim)
    have hEq := chainType_eq_of_chainEquiv hEmp (r := r) Fin.elim0
      (Fin.snoc (liftSetsFinPow M V 0) S)
    have h0 : (hEmp.toOrderIso ∘ (Fin.elim0 : Fin 0 → _)) = Fin.elim0 := by funext i; exact i.elim0
    rw [h0, chainType_empty] at hEq
    rw [hEq]
    exact emptyType_mem_starClosure _
  | succ m' =>
    exact plusClosure_subset_starClosure _ (finPow_so_mem_plusClosure M V m' S)

private theorem finPow_so_append {k r n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier)
    (m₁ m₂ : ℕ) (S₁ : Set (M.finPow m₁).carrier) (S₂ : Set (M.finPow m₂).carrier) :
    ∃ S : Set (M.finPow (m₁ + m₂)).carrier,
      chainType r (M.finPow (m₁ + m₂)) Fin.elim0 (Fin.snoc (liftSetsFinPow M V (m₁ + m₂)) S) =
        addType
          (chainType r (M.finPow m₁) Fin.elim0 (Fin.snoc (liftSetsFinPow M V m₁) S₁))
          (chainType r (M.finPow m₂) Fin.elim0 (Fin.snoc (liftSetsFinPow M V m₂) S₂)) := by
  let S : Set (M.finPow (m₁ + m₂)).carrier :=
    { p | if h : (ofLex p).1.1 < m₁ then
            toLex (⟨⟨(ofLex p).1.1, h⟩, (ofLex p).2⟩ : Σ _ : Fin m₁, M.carrier) ∈ S₁
          else
            toLex (⟨⟨(ofLex p).1.1 - m₁, by omega⟩, (ofLex p).2⟩ : Σ _ : Fin m₂, M.carrier) ∈ S₂ }
  refine ⟨S, ?_⟩
  let Vfull : Fin (n + 1) → Set (Chain.sigmaSum (fun _ : Fin (m₁ + m₂) => M)).carrier :=
    Fin.snoc (liftSetsFinPow M V (m₁ + m₂)) S
  have hS := chainType_sigmaSum_splitPred (r := r) (fun _ : Fin (m₁ + m₂) => M) Vfull
    (fun i : Fin (m₁ + m₂) => i.1 < m₁) (fun x y hxy hy => lt_of_le_of_lt hxy hy)
  let eL : Fin m₁ ≃o { i : Fin (m₁ + m₂) // i.1 < m₁ } :=
    orderIsoOfStrictMonoSurj (fun i => ⟨⟨i.1, by omega⟩, i.2⟩)
      (fun _ _ h => h) (fun ⟨i, hi⟩ => ⟨⟨i.1, hi⟩, Subtype.ext (Fin.ext rfl)⟩)
  let eR : Fin m₂ ≃o { i : Fin (m₁ + m₂) // ¬ i.1 < m₁ } :=
    orderIsoOfStrictMonoSurj (fun i => ⟨⟨m₁ + i.1, by omega⟩, by dsimp; omega⟩)
      (fun a b hab => by
        change m₁ + a.1 < m₁ + b.1
        have : a.1 < b.1 := hab
        omega)
      (fun ⟨i, hi⟩ => ⟨⟨i.1 - m₁, by omega⟩, Subtype.ext (Fin.ext (by dsimp; omega))⟩)
  refine hS.trans ?_
  rw [chainType_sigmaSum_reindex eL (fun _ => M), chainType_sigmaSum_reindex eR (fun _ => M)]
  congr 1
  · congr 1
    funext j
    refine Fin.lastCases ?_ ?_ j
    · ext p
      refine (mem_snoc_last (liftSetsFinPow M V (m₁ + m₂)) S _).trans ?_
      refine Iff.trans ?_ (mem_snoc_last (liftSetsFinPow M V m₁) S₁ _).symm
      change (if h : (ofLex p).1.1 < m₁ then _ else _) ↔ _
      have hlt : (ofLex p).1.1 < m₁ := (ofLex p).1.2
      simp only [hlt, ↓reduceDIte]
      rfl
    · intro j₀; ext p
      exact (mem_snoc_castSucc (liftSetsFinPow M V (m₁ + m₂)) S j₀ _).trans
        (mem_snoc_castSucc (liftSetsFinPow M V m₁) S₁ j₀ _).symm
  · congr 1
    funext j
    refine Fin.lastCases ?_ ?_ j
    · ext p
      obtain ⟨⟨i, a⟩, rfl⟩ := toLex.surjective p
      refine (mem_snoc_last (liftSetsFinPow M V (m₁ + m₂)) S _).trans ?_
      refine Iff.trans ?_ (mem_snoc_last (liftSetsFinPow M V m₂) S₂ _).symm
      change (if h : m₁ + i.1 < m₁ then _ else _) ↔
        toLex (⟨i, a⟩ : Σ _ : Fin m₂, M.carrier) ∈ S₂
      have hnot : ¬ (m₁ + i.1 < m₁) := by omega
      simp only [hnot, ↓reduceDIte]
      have hEqI : (⟨m₁ + i.1 - m₁, by omega⟩ : Fin m₂) = i := Fin.ext (by dsimp; omega)
      change toLex (⟨⟨m₁ + i.1 - m₁, by omega⟩, a⟩ : Σ _ : Fin m₂, M.carrier) ∈ S₂ ↔
        toLex (⟨i, a⟩ : Σ _ : Fin m₂, M.carrier) ∈ S₂
      rw [hEqI]
    · intro j₀; ext p
      exact (mem_snoc_castSucc (liftSetsFinPow M V (m₁ + m₂)) S j₀ _).trans
        (mem_snoc_castSucc (liftSetsFinPow M V m₂) S₂ j₀ _).symm

theorem exists_finPow_of_mem_plusClosure {k r n : ℕ} (M : Chain.{0} k)
    (V : Fin n → Set M.carrier) {u : MSOType k r 0 (n + 1)}
    (hu : u ∈ plusClosure (chainType (r + 1) M Fin.elim0 V).2.2) :
    ∃ (m : ℕ) (_ : 0 < m) (S : Set (M.finPow m).carrier),
      chainType r (M.finPow m) Fin.elim0 (Fin.snoc (liftSetsFinPow M V m) S) = u := by
  refine plusClosure_ind (P := fun t => ∃ (m : ℕ) (_ : 0 < m) (S : Set (M.finPow m).carrier),
      chainType r (M.finPow m) Fin.elim0 (Fin.snoc (liftSetsFinPow M V m) S) = t) ?_ ?_ u hu
  · intro t ht
    rw [mem_chainType_soSet] at ht
    obtain ⟨S₀, rfl⟩ := ht
    let S₁ : Set (M.finPow 1).carrier := { p | (ofLex p).2 ∈ S₀ }
    refine ⟨1, Nat.zero_lt_one, S₁, ?_⟩
    refine (chainType_sigmaSum_unique (r := r) (i₀ := (0 : Fin 1))
      (fun i => Fin.ext (by omega)) (fun _ : Fin 1 => M)
      (Fin.snoc (liftSetsFinPow M V 1) S₁)).trans ?_
    congr 1
    funext j
    refine Fin.lastCases ?_ ?_ j
    · ext a
      exact (mem_snoc_last (liftSetsFinPow M V 1) S₁ _).trans (mem_snoc_last V S₀ _).symm
    · intro j₀; ext a
      exact (mem_snoc_castSucc (liftSetsFinPow M V 1) S₁ j₀ _).trans
        (mem_snoc_castSucc V S₀ j₀ _).symm
  · rintro t₁ t₂ ⟨m₁, hm₁, S₁, rfl⟩ ⟨m₂, hm₂, S₂, rfl⟩
    obtain ⟨S, hS⟩ := finPow_so_append (r := r) M V m₁ m₂ S₁ S₂
    exact ⟨m₁ + m₂, Nat.add_pos_left hm₁ m₂, S, hS⟩

theorem exists_finPow_of_mem_starClosure {k r n : ℕ} (M : Chain.{0} k)
    (V : Fin n → Set M.carrier) {u : MSOType k r 0 (n + 1)}
    (hu : u ∈ starClosure (chainType (r + 1) M Fin.elim0 V).2.2) :
    ∃ (m : ℕ) (S : Set (M.finPow m).carrier),
      chainType r (M.finPow m) Fin.elim0 (Fin.snoc (liftSetsFinPow M V m) S) = u := by
  refine starClosure_ind
    (P := fun t => ∃ (m : ℕ) (S : Set (M.finPow m).carrier),
      chainType r (M.finPow m) Fin.elim0 (Fin.snoc (liftSetsFinPow M V m) S) = t)
    ?_ ?_ ?_ u hu
  · refine ⟨0, ∅, ?_⟩
    have hEmp : ChainEquiv (Chain.empty k) (M.finPow 0) :=
      chainEquivOfStrictMonoSurj (fun e => e.elim) (fun e => e.elim)
        (fun p => (ofLex p).1.elim0) (fun _ e => e.elim)
    have hEq := chainType_eq_of_chainEquiv hEmp (r := r) Fin.elim0
      (Fin.snoc (liftSetsFinPow M V 0) ∅)
    have h0 : (hEmp.toOrderIso ∘ (Fin.elim0 : Fin 0 → _)) = Fin.elim0 := by funext i; exact i.elim0
    rw [h0, chainType_empty] at hEq
    exact hEq
  · intro t ht
    obtain ⟨m, _, S, hS⟩ := exists_finPow_of_mem_plusClosure M V (subset_plusClosure _ ht)
    exact ⟨m, S, hS⟩
  · rintro t₁ t₂ ⟨m₁, S₁, rfl⟩ ⟨m₂, S₂, rfl⟩
    obtain ⟨S, hS⟩ := finPow_so_append (r := r) M V m₁ m₂ S₁ S₂
    exact ⟨m₁ + m₂, S, hS⟩

/-! ### `omegaPow` Inductive Step -/

/-- Split `ℕ` at `i₀` into `Fin i₀ + Unit + ℕ`. -/
private noncomputable def omegaSplitAtEquiv {k : ℕ} (M : Chain.{0} k) (i₀ : ℕ) :
    ChainEquiv ((M.finPow i₀).sum (M.sum M.omegaPow)) M.omegaPow := by
  let A := (M.finPow i₀).sum (M.sum M.omegaPow)
  let g : A.carrier → M.omegaPow.carrier := fun x =>
    match ofLex x with
    | Sum.inl p => toLex ⟨(ofLex p).1.1, (ofLex p).2⟩
    | Sum.inr q =>
        match ofLex q with
        | Sum.inl a => toLex ⟨i₀, a⟩
        | Sum.inr p => toLex ⟨i₀ + 1 + (ofLex p).1, (ofLex p).2⟩
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨p | q, rfl⟩ := toLex.surjective x <;> obtain ⟨p' | q', rfl⟩ := toLex.surjective y
    · have hpq := sigmaLex_const_lt_iff.mp (Sum.Lex.inl_lt_inl_iff.mp hxy)
      apply sigmaLex_const_lt_iff.mpr
      rcases hpq with hlt | ⟨heq, hlt⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨congrArg Fin.val heq, hlt⟩
    · obtain ⟨a₂ | p₂, rfl⟩ := toLex.surjective q'
      · exact sigmaLex_const_lt_iff.mpr (Or.inl (ofLex p).1.2)
      · apply sigmaLex_const_lt_iff.mpr
        left
        change (ofLex p).1.1 < i₀ + 1 + (ofLex p₂).1
        have := (ofLex p).1.2
        omega
    · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr p' q))
    · have hq : q < q' := Sum.Lex.inr_lt_inr_iff.mp hxy
      obtain ⟨a₁ | p₁, rfl⟩ := toLex.surjective q <;>
        obtain ⟨a₂ | p₂, rfl⟩ := toLex.surjective q'
      · exact sigmaLex_const_lt_iff.mpr (Or.inr ⟨rfl, Sum.Lex.inl_lt_inl_iff.mp hq⟩)
      · apply sigmaLex_const_lt_iff.mpr
        left
        change i₀ < i₀ + 1 + (ofLex p₂).1
        omega
      · exact absurd hq (not_lt_of_ge (Sum.Lex.inl_le_inr a₂ p₁))
      · have hp := sigmaLex_const_lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hq)
        apply sigmaLex_const_lt_iff.mpr
        rcases hp with hlt | ⟨heq, hlt⟩
        · left
          have hlt' : (ofLex p₁).1 < (ofLex p₂).1 := hlt
          change i₀ + 1 + (ofLex p₁).1 < i₀ + 1 + (ofLex p₂).1
          omega
        · right
          have heq' : (ofLex p₁).1 = (ofLex p₂).1 := heq
          refine ⟨?_, hlt⟩
          change i₀ + 1 + (ofLex p₁).1 = i₀ + 1 + (ofLex p₂).1
          omega
  have hSurj : Function.Surjective g := by
    intro y
    obtain ⟨⟨m, a⟩, rfl⟩ := toLex.surjective y
    by_cases hlt : m < i₀
    · exact ⟨Sum.inlₗ (toLex ⟨⟨m, hlt⟩, a⟩), rfl⟩
    · by_cases heq : m = i₀
      · subst heq; exact ⟨Sum.inrₗ (Sum.inlₗ a), rfl⟩
      · refine ⟨Sum.inrₗ (Sum.inrₗ (toLex ⟨m - i₀ - 1, a⟩)), ?_⟩
        apply toLex.injective
        refine Sigma.ext ?_ (heq_of_eq rfl)
        change i₀ + 1 + (m - i₀ - 1) = m
        omega
  have hPred : ∀ p x, M.omegaPow.pred p (g x) ↔ A.pred p x := by
    intro p x
    obtain ⟨q | q, rfl⟩ := toLex.surjective x
    · rfl
    · obtain ⟨a | q', rfl⟩ := toLex.surjective q <;> rfl
  exact chainEquivOfStrictMonoSurj g hMono hSurj hPred

private theorem omegaPow_fo_at {k r n : ℕ} (M : Chain.{0} k) (V : Fin n → Set M.carrier)
    (i₀ : ℕ) (c : M.carrier) :
    chainType r M.omegaPow (Fin.snoc Fin.elim0 (toLex (⟨i₀, c⟩ : Σ _ : ℕ, M.carrier)))
        (liftSetsOmega M V) =
      addType (finPowType (chainType r M Fin.elim0 V) i₀)
        (addType (chainType r M (Fin.snoc Fin.elim0 c) V)
          (chainType r M.omegaPow Fin.elim0 (liftSetsOmega M V))) := by
  let e := omegaSplitAtEquiv M i₀
  have hFin : finPowType (chainType r M Fin.elim0 V) i₀ =
      chainType r (M.finPow i₀) Fin.elim0 (liftSetsFinPow M V i₀) :=
    (chainType_finPow M V i₀).symm
  rw [hFin,
      ← chainType_sum r M M.omegaPow (Fin.snoc Fin.elim0 c) Fin.elim0 V (liftSetsOmega M V),
      ← chainType_sum r (M.finPow i₀) (M.sum M.omegaPow) Fin.elim0
        (Fin.append (Sum.inlₗ ∘ Fin.snoc Fin.elim0 c) (Sum.inrₗ ∘ Fin.elim0))
        (liftSetsFinPow M V i₀) _,
      ← chainType_congr e r]
  congr 1
  · funext i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    have hzero : (0 : Fin (0 + (1 + 0))) = Fin.natAdd 0 (Fin.castAdd 0 (0 : Fin 1)) := by
      ext; simp
    have h0 : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl
    have hsnoc : Fin.snoc (α := fun _ => M.carrier) Fin.elim0 c (0 : Fin 1) = c := by
      rw [h0]; exact Fin.snoc_last (α := fun _ => M.carrier) c Fin.elim0
    have h2 : Fin.append (Sum.inlₗ ∘ (Fin.elim0 : Fin 0 → (M.finPow i₀).carrier))
        (Sum.inrₗ ∘ Fin.append (Sum.inlₗ ∘ Fin.snoc Fin.elim0 c)
          (Sum.inrₗ ∘ (Fin.elim0 : Fin 0 → M.omegaPow.carrier)))
        (0 : Fin (0 + (1 + 0))) = Sum.inrₗ (Sum.inlₗ c) := by
      rw [hzero, Fin.append_right, Function.comp_apply, Fin.append_left, Function.comp_apply, hsnoc]
    have hLhs : Fin.snoc (α := fun _ => M.omegaPow.carrier) Fin.elim0
        (toLex (⟨i₀, c⟩ : Σ _ : ℕ, M.carrier)) (0 : Fin 1) =
        toLex (⟨i₀, c⟩ : Σ _ : ℕ, M.carrier) := by
      rw [h0]
      exact Fin.snoc_last (α := fun _ => M.omegaPow.carrier)
        (toLex (⟨i₀, c⟩ : Σ _ : ℕ, M.carrier)) Fin.elim0
    have hRhs : e.toOrderIso (Fin.append (Sum.inlₗ ∘ (Fin.elim0 : Fin 0 → (M.finPow i₀).carrier))
        (Sum.inrₗ ∘ Fin.append (Sum.inlₗ ∘ Fin.snoc Fin.elim0 c)
          (Sum.inrₗ ∘ (Fin.elim0 : Fin 0 → M.omegaPow.carrier)))
        (0 : Fin (0 + (1 + 0)))) = toLex (⟨i₀, c⟩ : Σ _ : ℕ, M.carrier) :=
      (congrArg e.toOrderIso h2).trans rfl
    exact hLhs.trans hRhs.symm
  · funext j
    ext z
    obtain ⟨⟨m, a⟩, rfl⟩ := toLex.surjective z
    constructor
    · intro ha
      by_cases hlt : m < i₀
      · exact ⟨Sum.inlₗ (toLex ⟨⟨m, hlt⟩, a⟩), Or.inl ⟨toLex ⟨⟨m, hlt⟩, a⟩, ha, rfl⟩, rfl⟩
      · by_cases heq : m = i₀
        · subst heq
          exact ⟨Sum.inrₗ (Sum.inlₗ a), Or.inr ⟨Sum.inlₗ a, Or.inl ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
        · refine ⟨Sum.inrₗ (Sum.inrₗ (toLex ⟨m - i₀ - 1, a⟩)),
            Or.inr ⟨Sum.inrₗ (toLex ⟨m - i₀ - 1, a⟩),
              Or.inr ⟨toLex ⟨m - i₀ - 1, a⟩, ha, rfl⟩, rfl⟩, ?_⟩
          apply toLex.injective
          refine Sigma.ext ?_ (heq_of_eq rfl)
          change i₀ + 1 + (m - i₀ - 1) = m
          omega
    · rintro ⟨w, hw, hwEq⟩
      obtain ⟨p | q, rfl⟩ := toLex.surjective w
      · rcases hw with ⟨p', hp', hEq⟩ | ⟨_, _, hEq⟩
        · have := Sum.inl.inj (toLex.injective hEq)
          subst this
          have hA : (ofLex p').2 = a := congrArg (fun u => (ofLex u).2) hwEq
          change a ∈ V j
          rwa [← hA]
        · cases toLex.injective hEq
      · rcases hw with ⟨_, _, hEq⟩ | ⟨q', hq', hEq⟩
        · cases toLex.injective hEq
        · have := Sum.inr.inj (toLex.injective hEq)
          subst this
          rcases hq' with ⟨a', ha', rfl⟩ | ⟨p', hp', rfl⟩
          · have hA : a' = a := congrArg (fun u => (ofLex u).2) hwEq
            change a ∈ V j
            rwa [← hA]
          · have hA : (ofLex p').2 = a := congrArg (fun u => (ofLex u).2) hwEq
            change a ∈ V j
            rwa [← hA]

/-- Split `ℕ` by a strictly increasing sequence `f : ℕ → ℕ` into
`Fin (f 0) ⊕ₗ Σₗ p : ℕ, Fin (f (p + 1) - f p)`. -/
private noncomputable def natSplitBySeq (f : ℕ → ℕ) (hf : StrictMono f) :
    (Fin (f 0) ⊕ₗ Σₗ p : ℕ, Fin (f (p + 1) - f p)) ≃o ℕ := by
  let g : (Fin (f 0) ⊕ₗ Σₗ p : ℕ, Fin (f (p + 1) - f p)) → ℕ := fun x =>
    match ofLex x with
    | Sum.inl i => i.1
    | Sum.inr p => f (ofLex p).1 + (ofLex p).2.1
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨i | p, rfl⟩ := toLex.surjective x <;> obtain ⟨j | q, rfl⟩ := toLex.surjective y
    · have hij : i < j := Sum.Lex.inl_lt_inl_iff.mp hxy
      exact hij
    · obtain ⟨⟨p₁, k₁⟩, rfl⟩ := toLex.surjective q
      have h0 : f 0 ≤ f p₁ := hf.monotone (Nat.zero_le _)
      change i.1 < f p₁ + k₁.1
      omega
    · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr j p))
    · have hpq := sigmaLex_lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hxy)
      obtain ⟨⟨p₁, k₁⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨p₂, k₂⟩, rfl⟩ := toLex.surjective q
      change f p₁ + k₁.1 < f p₂ + k₂.1
      rcases hpq with hlt | ⟨heq, hlt⟩
      · have h1 : f (p₁ + 1) ≤ f p₂ := hf.monotone (Nat.succ_le_of_lt hlt)
        have h2 : f p₁ < f (p₁ + 1) := hf (Nat.lt_succ_self p₁)
        omega
      · simp only [ofLex_toLex] at heq hlt
        subst heq
        have : k₁.1 < k₂.1 := hlt
        omega
  have hSurj : Function.Surjective g := by
    intro m
    by_cases hlt : m < f 0
    · exact ⟨Sum.inlₗ ⟨m, hlt⟩, rfl⟩
    · have hExists : ∃ p : ℕ, f p ≤ m ∧ m < f (p + 1) := by
        induction m with
        | zero =>
          have h01 : f 0 < f (0 + 1) := hf (Nat.lt_succ_self 0)
          exact ⟨0, by omega, by omega⟩
        | succ m' ih =>
          by_cases hlt' : m' < f 0
          · have h01 : f 0 < f (0 + 1) := hf (Nat.lt_succ_self 0)
            exact ⟨0, by omega, by omega⟩
          · obtain ⟨p, hp1, hp2⟩ := ih hlt'
            by_cases hEq : m' + 1 = f (p + 1)
            · have hstep : f (p + 1) < f (p + 1 + 1) := hf (Nat.lt_succ_self (p + 1))
              exact ⟨p + 1, by omega, by omega⟩
            · exact ⟨p, by omega, by omega⟩
      obtain ⟨p, hp1, hp2⟩ := hExists
      refine ⟨Sum.inrₗ (toLex ⟨p, ⟨m - f p, by omega⟩⟩), ?_⟩
      change f p + (m - f p) = m
      omega
  exact orderIsoOfStrictMonoSurj g hMono hSurj

/-- Split `ℕ` by a prefix length `m₁` and positive period `m₂` into `Fin m₁ ⊕ₗ (ℕ ×ₗ Fin m₂)`. -/
private noncomputable def natSplitPrefixPeriod (m₁ m₂ : ℕ) (hm₂ : 0 < m₂) :
    (Fin m₁ ⊕ₗ Σₗ _ : ℕ, Fin m₂) ≃o ℕ := by
  let g : (Fin m₁ ⊕ₗ Σₗ _ : ℕ, Fin m₂) → ℕ := fun x =>
    match ofLex x with
    | Sum.inl i => i.1
    | Sum.inr p => m₁ + (ofLex p).1 * m₂ + (ofLex p).2.1
  have hMono : StrictMono g := by
    intro x y hxy
    obtain ⟨i | p, rfl⟩ := toLex.surjective x <;> obtain ⟨j | q, rfl⟩ := toLex.surjective y
    · have hij : i < j := Sum.Lex.inl_lt_inl_iff.mp hxy
      exact hij
    · obtain ⟨⟨p₁, k₁⟩, rfl⟩ := toLex.surjective q
      change i.1 < m₁ + p₁ * m₂ + k₁.1
      omega
    · exact absurd hxy (not_lt_of_ge (Sum.Lex.inl_le_inr j p))
    · have hpq := sigmaLex_const_lt_iff.mp (Sum.Lex.inr_lt_inr_iff.mp hxy)
      obtain ⟨⟨p₁, k₁⟩, rfl⟩ := toLex.surjective p
      obtain ⟨⟨p₂, k₂⟩, rfl⟩ := toLex.surjective q
      change m₁ + p₁ * m₂ + k₁.1 < m₁ + p₂ * m₂ + k₂.1
      rcases hpq with hlt | ⟨heq, hlt⟩
      · have hlt' : p₁ < p₂ := hlt
        have : (p₁ + 1) * m₂ ≤ p₂ * m₂ := Nat.mul_le_mul_right m₂ (Nat.succ_le_of_lt hlt')
        have hstep : (p₁ + 1) * m₂ = p₁ * m₂ + m₂ := by rw [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [ofLex_toLex] at heq hlt
        subst heq
        have : k₁.1 < k₂.1 := hlt
        omega
  have hSurj : Function.Surjective g := by
    intro m
    by_cases hlt : m < m₁
    · exact ⟨Sum.inlₗ ⟨m, hlt⟩, rfl⟩
    · refine ⟨Sum.inrₗ (toLex ⟨(m - m₁) / m₂, ⟨(m - m₁) % m₂, Nat.mod_lt _ hm₂⟩⟩), ?_⟩
      change m₁ + (m - m₁) / m₂ * m₂ + (m - m₁) % m₂ = m
      have hdiv := Nat.div_add_mod (m - m₁) m₂
      rw [Nat.mul_comm] at hdiv
      omega
  exact orderIsoOfStrictMonoSurj g hMono hSurj

/-- Inductive step proving `chainType (r + 1) M.omegaPow = omegaType (chainType (r + 1) M)`
assuming exactness of `omegaType` at rank `r`. -/
theorem omegaStep_exact {k r n : ℕ}
    (ihOmega : ∀ {n' : ℕ} (M : Chain.{0} k) (V : Fin n' → Set M.carrier),
      chainType r M.omegaPow Fin.elim0 (liftSetsOmega M V) =
        omegaType (chainType r M Fin.elim0 V))
    (M : Chain.{0} k) (V : Fin n → Set M.carrier) :
    chainType (r + 1) M.omegaPow Fin.elim0 (liftSetsOmega M V) =
      omegaType (chainType (r + 1) M Fin.elim0 V) := by
  rw [omegaType_succ]
  refine Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ ?_)
  · -- FO extensions
    ext s
    rw [mem_chainType_foSet, Finset.mem_image]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨⟨i₀, c⟩, rfl⟩ := toLex.surjective a
      rw [omegaPow_fo_at M V i₀ c, ihOmega M V, ← chainType_proj r M Fin.elim0 V]
      exact ⟨(finPowType (chainType r M Fin.elim0 V) i₀, chainType r M (Fin.snoc Fin.elim0 c) V),
        Finset.mem_product.mpr ⟨by
          rw [chainType_proj]
          exact finPowType_mem_starClosure_realized M V i₀,
          (mem_chainType_foSet _ _ _ _).mpr ⟨c, rfl⟩⟩, by rw [chainType_proj]⟩
    · rintro ⟨⟨p₁, p₂⟩, hprod, rfl⟩
      rcases Finset.mem_product.mp hprod with ⟨hp₁, hp₂⟩
      rw [chainType_proj] at hp₁
      have hPow : ∃ m₀ : ℕ, finPowType (chainType r M Fin.elim0 V) m₀ = p₁ := by
        refine starClosure_ind
          (P := fun t => ∃ m₀ : ℕ, finPowType (chainType r M Fin.elim0 V) m₀ = t)
          ⟨0, finPowType_zero _⟩ ?_ ?_ p₁ hp₁
        · intro t ht
          rw [Finset.mem_singleton.mp ht]
          exact ⟨1, finPowType_one_realized M V⟩
        · rintro t₁ t₂ ⟨m₁, rfl⟩ ⟨m₂, rfl⟩
          exact ⟨m₁ + m₂, finPowType_add_realized M V m₁ m₂⟩
      obtain ⟨m₀, rfl⟩ := hPow
      obtain ⟨c, rfl⟩ := (mem_chainType_foSet _ _ _ _).mp hp₂
      refine ⟨toLex ⟨m₀, c⟩, ?_⟩
      rw [omegaPow_fo_at M V m₀ c, ihOmega M V, chainType_proj]
  · -- SO extensions
    ext s
    rw [mem_chainType_soSet, Finset.mem_image]
    constructor
    · rintro ⟨S, rfl⟩
      let segSet : (i d : ℕ) → Set (M.finPow d).carrier := fun i d =>
        { p | toLex (⟨i + (ofLex p).1.1, (ofLex p).2⟩ : Σ _ : ℕ, M.carrier) ∈ S }
      let colFn : ℕ → ℕ → MSOType k r 0 (n + 1) := fun i j =>
        chainType r (M.finPow (j - i)) Fin.elim0
          (Fin.snoc (liftSetsFinPow M V (j - i)) (segSet i (j - i)))
      obtain ⟨col, f, hfMono, hfCol⟩ := ramsey_pairs colFn
      have hColMem : col ∈ plusClosure (chainType (r + 1) M Fin.elim0 V).2.2 := by
        rw [← hfCol 0 1 Nat.zero_lt_one]
        have hpos : 0 < f 1 - f 0 := Nat.sub_pos_of_lt (hfMono Nat.zero_lt_one)
        dsimp only [colFn]
        generalize hsub : f 1 - f 0 = d at hpos ⊢
        cases d with
        | zero => omega
        | succ d' => exact finPow_so_mem_plusClosure M V d' _
      have hPrefMem : colFn 0 (f 0) ∈ starClosure (chainType (r + 1) M Fin.elim0 V).2.2 := by
        simpa [colFn] using finPow_so_mem_starClosure M V (f 0) (segSet 0 (f 0))
      refine ⟨(colFn 0 (f 0), col), Finset.mem_product.mpr ⟨hPrefMem, hColMem⟩, ?_⟩
      symm
      let eIdx := natSplitBySeq f hfMono
      have hSplit := chainType_sigmaSum_of_sumSigma (r := r) eIdx M
        (Fin.snoc (liftSetsOmega M V) S)
      refine hSplit.trans ?_
      congr 1
      · dsimp only [colFn]
        have hsub0 : f 0 - 0 = f 0 := Nat.sub_zero _
        rw [hsub0]
        congr 1
        funext j
        refine Fin.lastCases ?_ ?_ j
        · ext p
          refine (mem_snoc_last (liftSetsOmega M V) S _).trans ?_
          refine Iff.trans ?_ (mem_snoc_last (liftSetsFinPow M V (f 0)) (segSet 0 (f 0)) _).symm
          change toLex (⟨(ofLex p).1.1, (ofLex p).2⟩ : Σ _ : ℕ, M.carrier) ∈ S ↔
            toLex (⟨0 + (ofLex p).1.1, (ofLex p).2⟩ : Σ _ : ℕ, M.carrier) ∈ S
          simp
        · intro j₀; ext p
          exact (mem_snoc_castSucc (liftSetsOmega M V) S j₀ _).trans
            (mem_snoc_castSucc (liftSetsFinPow M V (f 0)) (segSet 0 (f 0)) j₀ _).symm
      · let B₀ : Chain.{0} k := M.finPow (f 1 - f 0)
        let VB₀ : Fin (n + 1) → Set B₀.carrier :=
          Fin.snoc (liftSetsFinPow M V (f 1 - f 0)) (segSet (f 0) (f 1 - f 0))
        have hColEq : col = chainType r B₀ Fin.elim0 VB₀ := (hfCol 0 1 Nat.zero_lt_one).symm
        rw [hColEq, ← ihOmega B₀ VB₀]
        apply chainType_sigmaSum_congr
        intro p
        have hpEq : colFn (f p) (f (p + 1)) = col := hfCol p (p + 1) (Nat.lt_succ_self p)
        let Vfull : Fin (n + 1) → Set (Chain.sigmaSum (fun _ : ℕ => M)).carrier :=
          Fin.snoc (liftSetsOmega M V) S
        have hL :
            chainType r (Chain.sigmaSum fun _ : Fin (f (p + 1) - f p) => M) Fin.elim0
              (sigmaLiftSets (fun c : ℕ => Chain.sigmaSum fun _ : Fin (f (c + 1) - f c) => M)
                (fun j => { q | toLex
                  (⟨eIdx (Sum.inrₗ (toLex ⟨(ofLex q).1, (ofLex (ofLex q).2).1⟩)),
                    (ofLex (ofLex q).2).2⟩ : Σ _ : ℕ, M.carrier) ∈ Vfull j }) p) =
            colFn (f p) (f (p + 1)) := by
          dsimp only [colFn]
          congr 1
          funext j
          refine Fin.lastCases ?_ ?_ j
          · ext q
            rw [mem_sigmaLiftSets]
            refine (mem_snoc_last (liftSetsOmega M V) S _).trans ?_
            refine Iff.trans ?_
              (mem_snoc_last (liftSetsFinPow M V (f (p + 1) - f p))
                (segSet (f p) (f (p + 1) - f p)) _).symm
            rfl
          · intro j₀; ext q
            rw [mem_sigmaLiftSets]
            exact (mem_snoc_castSucc (liftSetsOmega M V) S j₀ _).trans
              (mem_snoc_castSucc (liftSetsFinPow M V (f (p + 1) - f p))
                (segSet (f p) (f (p + 1) - f p)) j₀ _).symm
        have hR :
            chainType r B₀ Fin.elim0 (sigmaLiftSets (fun _ : ℕ => B₀) (liftSetsOmega B₀ VB₀) p) =
            chainType r B₀ Fin.elim0 VB₀ := by
          congr 1
          funext j
          ext q
          exact (mem_sigmaLiftSets (fun _ : ℕ => B₀) (liftSetsOmega B₀ VB₀) p j q).trans Iff.rfl
        exact hL.trans (hpEq.trans (hColEq.trans hR.symm))
    · rintro ⟨⟨p₁, p₂⟩, hprod, rfl⟩
      rcases Finset.mem_product.mp hprod with ⟨hp₁, hp₂⟩
      obtain ⟨m₁, S₁, rfl⟩ := exists_finPow_of_mem_starClosure M V hp₁
      obtain ⟨m₂, hm₂, S₂, rfl⟩ := exists_finPow_of_mem_plusClosure M V hp₂
      let eIdx := natSplitPrefixPeriod m₁ m₂ hm₂
      let S : Set M.omegaPow.carrier :=
        { z | match ofLex (eIdx.symm (ofLex z).1) with
              | Sum.inl i => toLex (⟨i, (ofLex z).2⟩ : Σ _ : Fin m₁, M.carrier) ∈ S₁
              | Sum.inr p => toLex (⟨(ofLex p).2, (ofLex z).2⟩ : Σ _ : Fin m₂, M.carrier) ∈ S₂ }
      refine ⟨S, ?_⟩
      have hSplit := chainType_sigmaSum_of_sumSigma (r := r) eIdx M
        (Fin.snoc (liftSetsOmega M V) S)
      refine hSplit.trans ?_
      rw [← ihOmega (M.finPow m₂) (Fin.snoc (liftSetsFinPow M V m₂) S₂)]
      congr 1
      · congr 1
        funext j
        refine Fin.lastCases ?_ ?_ j
        · ext p
          refine (mem_snoc_last (liftSetsOmega M V) S _).trans ?_
          refine Iff.trans ?_ (mem_snoc_last (liftSetsFinPow M V m₁) S₁ _).symm
          have hInv : eIdx.symm (eIdx (Sum.inlₗ (ofLex p).1)) = Sum.inlₗ (ofLex p).1 :=
            eIdx.symm_apply_apply _
          change (match ofLex (eIdx.symm (eIdx (Sum.inlₗ (ofLex p).1))) with
            | Sum.inl i => toLex (⟨i, (ofLex p).2⟩ : Σ _ : Fin m₁, M.carrier) ∈ S₁
            | Sum.inr q => toLex (⟨(ofLex q).2, (ofLex p).2⟩ : Σ _ : Fin m₂, M.carrier) ∈ S₂) ↔ _
          rw [hInv]
          rfl
        · intro j₀; ext p
          exact (mem_snoc_castSucc (liftSetsOmega M V) S j₀ _).trans
            (mem_snoc_castSucc (liftSetsFinPow M V m₁) S₁ j₀ _).symm
      · congr 1
        funext j
        refine Fin.lastCases ?_ ?_ j
        · ext p
          obtain ⟨⟨idx, q⟩, rfl⟩ := toLex.surjective p
          obtain ⟨⟨j', a⟩, rfl⟩ := toLex.surjective q
          refine (mem_snoc_last (liftSetsOmega M V) S _).trans ?_
          refine Iff.trans ?_ (mem_snoc_last (liftSetsFinPow M V m₂) S₂ _).symm
          have hInv : eIdx.symm (eIdx (Sum.inrₗ (toLex (⟨idx, j'⟩ : Σ _ : ℕ, Fin m₂)))) =
              Sum.inrₗ (toLex ⟨idx, j'⟩) := eIdx.symm_apply_apply _
          change (match ofLex (eIdx.symm (eIdx (Sum.inrₗ (toLex (⟨idx, j'⟩ : Σ _ : ℕ, Fin m₂)))))
            with
            | Sum.inl i => toLex (⟨i, a⟩ : Σ _ : Fin m₁, M.carrier) ∈ S₁
            | Sum.inr r => toLex (⟨(ofLex r).2, a⟩ : Σ _ : Fin m₂, M.carrier) ∈ S₂) ↔ _
          rw [hInv]
          rfl
        · intro j₀; ext p
          exact (mem_snoc_castSucc (liftSetsOmega M V) S j₀ _).trans
            (mem_snoc_castSucc (liftSetsFinPow M V m₂) S₂ j₀ _).symm

end Papers.arxiv_2605_18248

end
