module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Guo, Tao Hu, Quanyu Tang, "The
   number of Laplacian eigenvalues of trees less than one", arXiv:2610.06899,
   https://arxiv.org/abs/2610.06899v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06899.Defs
public import Papers.arxiv_2610_06899.Preliminaries
public import Papers.arxiv_2610_06899.Section2_Spectral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum

/-!
# Section 5 Enumeration Bounds and Asymptotic Derivation for `arXiv:2610.06899v1`

This module formalizes the enumeration bounds and asymptotic consequences in Section 5 of Jiaxin
Guo, Tao Hu, and Quanyu Tang, *"The number of Laplacian eigenvalues of trees less than one"*
(`arXiv:2610.06899v1`), under standard Lean axioms:

1. **Isomorphism invariance and unlabeled class predicates**: `Iso.isClassOneExtremalTree_iff`,
   `Iso.isClassTwoExtremalTree_iff`, `IsUnlabeledClassOne`, and `IsUnlabeledClassTwo`.
2. **Combinatorial enumeration bounds (Lemma 5.1 proof)**:
   `unlabeledCount_isUnlabeledClassOne_le` ($\le 2^{n-1}$ for $n \ge 1$),
   `unlabeledCount_isUnlabeledClassTwo_le` ($\le (n-2) 2^{n-3}$ for $n \ge 3$), and
   `unlabeledCount_classOne_or_classTwo_le` ($\le (n+2) 2^{n-3}$ for $n \ge 3$).
3. **Asymptotic consequences of exponential counting bounds (Theorem 1.5 and Corollary 5.3)**:
   `tendsto_extremal_div_treeCount_of_exp_bounds` and
   `tendsto_plus_one_div_treeCount_of_exp_bounds`.
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph Finset

/-! ### 1. Isomorphism Invariance and Unlabeled Class Predicates -/

/-- Membership in Class (i) (`IsClassOneExtremalTree`) is invariant under graph isomorphism. -/
theorem Iso.isClassOneExtremalTree_iff {U₁ U₂ : Type*} {G : SimpleGraph U₁} {H : SimpleGraph U₂}
    (e : G ≃g H) :
    IsClassOneExtremalTree G ↔ IsClassOneExtremalTree H := by
  rw [isClassOneExtremalTree_def, isClassOneExtremalTree_def, Iso.diam_eq e]
  constructor
  · rintro ⟨D, mult, hD, hsupp, ⟨iso⟩⟩
    exact ⟨D, mult, hD, hsupp, ⟨e.symm.trans iso⟩⟩
  · rintro ⟨D, mult, hD, hsupp, ⟨iso⟩⟩
    exact ⟨D, mult, hD, hsupp, ⟨e.trans iso⟩⟩

/-- Membership in Class (ii) (`IsClassTwoExtremalTree`) is invariant under graph isomorphism. -/
theorem Iso.isClassTwoExtremalTree_iff {U₁ U₂ : Type*} {G : SimpleGraph U₁} {H : SimpleGraph U₂}
    (e : G ≃g H) :
    IsClassTwoExtremalTree G ↔ IsClassTwoExtremalTree H := by
  rw [isClassTwoExtremalTree_def, isClassTwoExtremalTree_def, Iso.diam_eq e]
  constructor
  · rintro ⟨k, r, t, hk, hrk, mult, hr1, ht1, hdiam, hsupp, ⟨iso⟩⟩
    exact ⟨k, r, t, hk, hrk, mult, hr1, ht1, hdiam, hsupp, ⟨e.symm.trans iso⟩⟩
  · rintro ⟨k, r, t, hk, hrk, mult, hr1, ht1, hdiam, hsupp, ⟨iso⟩⟩
    exact ⟨k, r, t, hk, hrk, mult, hr1, ht1, hdiam, hsupp, ⟨e.trans iso⟩⟩

/-- An unlabeled graph class `C : UnlabeledGraph n` belongs to Class (i) (`IsUnlabeledClassOne`)
if its representatives satisfy `IsClassOneExtremalTree`. -/
def IsUnlabeledClassOne {n : ℕ} (C : UnlabeledGraph n) : Prop :=
  liftUnlabeled (fun G ↦ IsClassOneExtremalTree G) C

/-- Definitional unfolding of `IsUnlabeledClassOne`. -/
theorem isUnlabeledClassOne_def {n : ℕ} (C : UnlabeledGraph n) :
    IsUnlabeledClassOne C = liftUnlabeled (fun G ↦ IsClassOneExtremalTree G) C := by rfl

/-- Characterization of `IsUnlabeledClassOne`. -/
@[simp]
theorem isUnlabeledClassOne_iff {n : ℕ} (C : UnlabeledGraph n) :
    IsUnlabeledClassOne C ↔ liftUnlabeled (fun G ↦ IsClassOneExtremalTree G) C := by rfl

/-- An unlabeled graph class `C : UnlabeledGraph n` belongs to Class (ii) (`IsUnlabeledClassTwo`)
if its representatives satisfy `IsClassTwoExtremalTree`. -/
def IsUnlabeledClassTwo {n : ℕ} (C : UnlabeledGraph n) : Prop :=
  liftUnlabeled (fun G ↦ IsClassTwoExtremalTree G) C

/-- Definitional unfolding of `IsUnlabeledClassTwo`. -/
theorem isUnlabeledClassTwo_def {n : ℕ} (C : UnlabeledGraph n) :
    IsUnlabeledClassTwo C = liftUnlabeled (fun G ↦ IsClassTwoExtremalTree G) C := by rfl

/-- Characterization of `IsUnlabeledClassTwo`. -/
@[simp]
theorem isUnlabeledClassTwo_iff {n : ℕ} (C : UnlabeledGraph n) :
    IsUnlabeledClassTwo C ↔ liftUnlabeled (fun G ↦ IsClassTwoExtremalTree G) C := by rfl

/-! ### 2. Stars-and-Bars Counting and Bounds for Class (i) and Class (ii) -/

private lemma finite_weakComp (k s : ℕ) :
    Finite {a : Fin (k + 1) → ℕ // ∑ i : Fin (k + 1), a i = s} := by
  have hsub : {a : Fin (k + 1) → ℕ | ∑ i : Fin (k + 1), a i = s} ⊆
      {a : Fin (k + 1) → ℕ | ∀ i, a i ≤ s} := fun a ha i ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq ha
  let f : {a : Fin (k + 1) → ℕ // ∑ i : Fin (k + 1), a i = s} → (Fin (k + 1) → Fin (s + 1)) :=
    fun a i ↦ ⟨a.1 i, Nat.lt_succ_of_le (hsub a.2 i)⟩
  have hf : Function.Injective f := fun a b hab ↦ Subtype.ext <| funext fun i ↦
    congrArg Fin.val (congrFun hab i)
  exact Finite.of_injective f hf

/-- Stars-and-bars: the number of weak compositions of `s` into `k + 1` nonnegative integer parts
is $\binom{s + k}{k}$. -/
private lemma natCard_weakComp (k s : ℕ) :
    Nat.card {a : Fin (k + 1) → ℕ // ∑ i : Fin (k + 1), a i = s} = (s + k).choose k := by
  induction k generalizing s with
  | zero =>
    have : Unique {a : Fin 1 → ℕ // ∑ i : Fin 1, a i = s} :=
      { default := ⟨fun _ ↦ s, by simp⟩
        uniq := fun ⟨a, ha⟩ ↦ Subtype.ext <| funext fun i ↦ by
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi; simpa using ha }
    rw [Nat.card_unique]; simp
  | succ k ihk =>
    induction s with
    | zero =>
      have : Unique {a : Fin (k + 2) → ℕ // ∑ i : Fin (k + 2), a i = 0} :=
        { default := ⟨fun _ ↦ 0, by simp⟩
          uniq := fun ⟨a, ha⟩ ↦ Subtype.ext <| funext fun i ↦
            (Finset.sum_eq_zero_iff.mp ha i (Finset.mem_univ i)) }
      rw [Nat.card_unique]; simp
    | succ s ihs =>
      have := finite_weakComp (k + 1) (s + 1)
      have := finite_weakComp k (s + 1)
      have := finite_weakComp (k + 1) s
      let e : {a : Fin (k + 2) → ℕ // ∑ i : Fin (k + 2), a i = s + 1} ≃
          {b : Fin (k + 1) → ℕ // ∑ i : Fin (k + 1), b i = s + 1} ⊕
          {c : Fin (k + 2) → ℕ // ∑ i : Fin (k + 2), c i = s} :=
        { toFun := fun a ↦
            if h0 : a.1 0 = 0 then
              Sum.inl ⟨fun i ↦ a.1 i.succ, by
                have h := a.2; rw [Fin.sum_univ_succ, h0, zero_add] at h; exact h⟩
            else
              Sum.inr ⟨Fin.cons (a.1 0 - 1) (fun i ↦ a.1 i.succ), by
                have h := a.2; rw [Fin.sum_univ_succ] at h ⊢
                simp only [Fin.cons_zero, Fin.cons_succ]; omega⟩
          invFun := Sum.elim
            (fun b ↦ ⟨Fin.cons 0 b.1, by rw [Fin.sum_univ_succ]; simp [b.2]⟩)
            (fun c ↦ ⟨Fin.cons (c.1 0 + 1) (fun i ↦ c.1 i.succ), by
              have h := c.2; rw [Fin.sum_univ_succ] at h ⊢
              simp only [Fin.cons_zero, Fin.cons_succ]; omega⟩)
          left_inv := fun ⟨a, ha⟩ ↦ by
            by_cases h0 : a 0 = 0
            · simp only [h0, ↓reduceDIte, Sum.elim_inl]
              refine Subtype.ext (funext fun i ↦ Fin.cases ?_ (fun _ ↦ rfl) i)
              simp [h0]
            · simp only [h0, ↓reduceDIte, Sum.elim_inr]
              refine Subtype.ext (funext fun i ↦ Fin.cases ?_ (fun _ ↦ rfl) i)
              simp only [Fin.cons_zero]; omega
          right_inv := fun x ↦ by
            cases x with
            | inl b =>
              simp only [Sum.elim_inl, Fin.cons_zero, ↓reduceDIte, Sum.inl.injEq]
              exact Subtype.ext (funext fun _ ↦ rfl)
            | inr c =>
              have hne : c.1 0 + 1 ≠ 0 := Nat.succ_ne_zero _
              simp only [Sum.elim_inr, Fin.cons_zero, hne, ↓reduceDIte, Sum.inr.injEq]
              refine Subtype.ext (funext fun i ↦ Fin.cases ?_ (fun _ ↦ rfl) i)
              simp }
      rw [Nat.card_congr e, Nat.card_sum, ihk (s + 1), ihs]
      have h1 : s + 1 + k = s + k + 1 := by omega
      have h2 : s + (k + 1) = s + k + 1 := by omega
      have h3 : s + 1 + (k + 1) = s + k + 1 + 1 := by omega
      rw [h1, h2, h3, ← Nat.choose_succ_succ]

private lemma card_le_of_cover_unlabeled {n : ℕ} {α : Type*} [Finite α]
    {P : UnlabeledGraph n → Prop} (Φ : α → UnlabeledGraph n)
    (hcover : ∀ C : UnlabeledGraph n, P C → ∃ x : α, Φ x = C) :
    Nat.card {C : UnlabeledGraph n // P C} ≤ Nat.card α := by
  choose g hg using fun C : {C : UnlabeledGraph n // P C} ↦ hcover C.1 C.2
  have hginj : Function.Injective g :=
    fun C₁ C₂ h ↦ Subtype.ext ((hg C₁).symm.trans (by rw [h, hg C₂]))
  exact Nat.card_le_card_of_injective g hginj

private noncomputable def mapIsoOfEquiv {U₁ U₂ : Type*} (G : SimpleGraph U₁) (e : U₁ ≃ U₂) :
    G ≃g G.map e.toEmbedding where
  toEquiv := e
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, a, b, hab, ha, hb⟩
      rw [← e.injective ha, ← e.injective hb]; exact hab
    · intro huv
      exact ⟨e.injective.ne huv.ne, u, v, huv, rfl, rfl⟩

/-- **Class (i) enumeration bound (Lemma 5.1 proof, lines 786–796)**: for every $n \ge 1$, the
number of unlabeled $n$-vertex trees in Class (i) is at most $2^{n-1}$. -/
theorem unlabeledCount_isUnlabeledClassOne_le {n : ℕ} (hn : 1 ≤ n) :
    unlabeledCount IsUnlabeledClassOne n ≤ 2 ^ (n - 1) := by
  classical
  rw [unlabeledCount_def]
  let Dom := Σ d : Fin n, {a : Fin (d.val + 1) → ℕ // ∑ i : Fin (d.val + 1), a i = n - 1 - d.val}
  have : ∀ d : Fin n, Finite {a : Fin (d.val + 1) →
    ℕ // ∑ i : Fin (d.val + 1), a i = n - 1 - d.val} :=
    fun d ↦ finite_weakComp d.val (n - 1 - d.val)
  have : Finite Dom := inferInstance
  let cardEq : ∀ x : Dom, Fintype.card (Fin (x.1.val + 1) ⊕ Σ i : Fin (x.1.val +
    1), Fin (x.2.1 i)) = n :=
    fun ⟨d, ⟨a, ha⟩⟩ ↦ by
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, ha]
      omega
  let Φ : Dom → UnlabeledGraph n := fun x ↦
    Quotient.mk (isoSetoid (Fin n))
      ((attachPendants (pathGraph (x.1.val + 1)) x.2.1).map
        (Fintype.equivFinOfCardEq (cardEq x)).toEmbedding)
  have hcover : ∀ C : UnlabeledGraph n, IsUnlabeledClassOne C → ∃ x : Dom, Φ x = C := by
    intro C hC
    rw [isUnlabeledClassOne_iff, liftUnlabeled_def] at hC
    obtain ⟨G, rfl, hG⟩ := hC
    rw [isClassOneExtremalTree_def] at hG
    obtain ⟨_, mult, _, _, ⟨iso⟩⟩ := hG
    have hcard := Fintype.card_congr iso.toEquiv
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_sigma] at hcard
    have hsum : ∑ i : Fin (G.diam + 1), mult i = n - 1 - G.diam := by omega
    let x : Dom := ⟨⟨G.diam, by omega⟩, ⟨mult, hsum⟩⟩
    refine ⟨x, Quotient.sound ?_⟩
    exact ⟨((mapIsoOfEquiv (attachPendants (pathGraph (x.1.val + 1)) x.2.1)
      (Fintype.equivFinOfCardEq (cardEq x))).symm.trans iso.symm)⟩
  refine (card_le_of_cover_unlabeled Φ hcover).trans_eq ?_
  have : ∀ d : Fin n, Fintype {a : Fin (d.val + 1) →
    ℕ // ∑ i : Fin (d.val + 1), a i = n - 1 - d.val} :=
    fun d ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  calc ∑ d : Fin n, Fintype.card {a : Fin (d.val + 1) →
    ℕ // ∑ i : Fin (d.val + 1), a i = n - 1 - d.val}
      = ∑ d : Fin n, (n - 1).choose d.val := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have hd := d.isLt
        rw [← Nat.card_eq_fintype_card, natCard_weakComp]
        congr 1; omega
    _ = ∑ d ∈ Finset.range n, (n - 1).choose d :=
      Fin.sum_univ_eq_sum_range (fun d ↦ (n - 1).choose d) n
    _ = ∑ d ∈ Finset.range ((n - 1) + 1), (n - 1).choose d :=
      congrArg (fun m ↦ ∑ d ∈ Finset.range m, (n - 1).choose d) (by omega)
    _ = 2 ^ (n - 1) := Nat.sum_range_choose (n - 1)

private def starGraphOptionEquivIso {t₁ t₂ : ℕ} (h : t₁ = t₂) :
    starGraph (none : Option (Fin t₁)) ≃g starGraph (none : Option (Fin t₂)) where
  toEquiv := Equiv.optionCongr (finCongr h)
  map_rel_iff' {u v} := by
    simp only [SimpleGraph.starGraph_adj, Equiv.optionCongr_apply]
    cases u <;> cases v <;> simp

private def bridgeJoinIsoOfEq {V₁ V₂ W₁ W₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂) {u₁ : V₁} {u₂ : V₂} {v₁ : W₁} {v₂ : W₂}
    (hu : e₁ u₁ = u₂) (hv : e₂ v₁ = v₂) :
    bridgeJoin G₁ H₁ u₁ v₁ ≃g bridgeJoin G₂ H₂ u₂ v₂ where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' {x y} := by
    cases x <;> cases y
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, bridgeJoin_adj_inl_inl]
      exact e₁.map_rel_iff
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, bridgeJoin_adj_inl_inr,
        ← hu, ← hv, RelIso.coe_fn_toEquiv, EmbeddingLike.apply_eq_iff_eq]
    · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, bridgeJoin_adj_inr_inl,
        ← hu, ← hv, RelIso.coe_fn_toEquiv, EmbeddingLike.apply_eq_iff_eq]
    · simp only [Equiv.sumCongr_apply, Sum.map_inr, bridgeJoin_adj_inr_inr]
      exact e₂.map_rel_iff

private lemma mul_choose_succ_eq (m d : ℕ) :
    (d + 1) * (m + 1).choose (d + 1) = (m + 1) * m.choose d := by
  induction m generalizing d with
  | zero =>
    cases d with
    | zero => simp
    | succ d => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < d + 2)]
  | succ m ih =>
    cases d with
    | zero => simp
    | succ d =>
      have h1 := ih (d + 1)
      have h2 := ih d
      have h3 : (m + 1).choose (d + 1) = m.choose d + m.choose (d + 1) :=
        Nat.choose_succ_succ m d
      have hL : (d + 2) * (m + 2).choose (d + 2) =
          (d + 1) * (m + 1).choose (d + 1) + (m + 1).choose (d + 1) +
            (d + 2) * (m + 1).choose (d + 2) := by
        rw [Nat.choose_succ_succ (m + 1) (d + 1)]; ring
      have hR : (m + 2) * (m + 1).choose (d + 1) =
          (m + 1) * m.choose d + (m + 1) * m.choose (d + 1) + (m + 1).choose (d + 1) := by
        calc (m + 2) * (m + 1).choose (d + 1)
            = (m + 1) * (m + 1).choose (d + 1) + (m + 1).choose (d + 1) := by ring
          _ = (m + 1) * (m.choose d + m.choose (d + 1)) + (m + 1).choose (d + 1) := by rw [h3]
          _ = (m + 1) * m.choose d + (m + 1) * m.choose (d + 1) + (m + 1).choose (d + 1) := by
            ring
      linarith

/-- **Class (ii) enumeration bound (Lemma 5.1 proof, lines 798–806)**: for every $n \ge 3$, the
number of unlabeled $n$-vertex trees in Class (ii) is at most $(n - 2) 2^{n - 3}$. -/
theorem unlabeledCount_isUnlabeledClassTwo_le {n : ℕ} (hn : 3 ≤ n) :
    unlabeledCount IsUnlabeledClassTwo n ≤ (n - 2) * 2 ^ (n - 3) := by
  classical
  rw [unlabeledCount_def]
  let Dom := Σ d : Fin (n - 2), Fin (d.val + 1) ×
    {a : Fin (d.val + 2) → ℕ // ∑ i : Fin (d.val + 2), a i = n - 3 - d.val}
  have : ∀ d : Fin (n - 2),
      Finite {a : Fin (d.val + 2) → ℕ // ∑ i : Fin (d.val + 2), a i = n - 3 - d.val} :=
    fun d ↦ finite_weakComp (d.val + 1) (n - 3 - d.val)
  have : Finite Dom := inferInstance
  let graphOf (x : Dom) :=
    bridgeJoin (attachPendants (pathGraph (x.1.val + 1)) (fun i ↦ x.2.2.1 i.succ))
      (starGraph (none : Option (Fin (x.2.2.1 0 + 1)))) (Sum.inl x.2.1) none
  have cardEq : ∀ x : Dom,
      Fintype.card ((Fin (x.1.val + 1) ⊕ Σ i : Fin (x.1.val + 1), Fin (x.2.2.1 i.succ)) ⊕
        Option (Fin (x.2.2.1 0 + 1))) = n := fun ⟨d, pos, ⟨a, ha⟩⟩ ↦ by
    have hsum := ha
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma, Fintype.card_option]
    omega
  let Φ : Dom → UnlabeledGraph n := fun x ↦
    Quotient.mk (isoSetoid (Fin n))
      ((graphOf x).map (Fintype.equivFinOfCardEq (cardEq x)).toEmbedding)
  have hcover : ∀ C : UnlabeledGraph n, IsUnlabeledClassTwo C → ∃ x : Dom, Φ x = C := by
    intro C hC
    rw [isUnlabeledClassTwo_iff, liftUnlabeled_def] at hC
    obtain ⟨G, rfl, hG⟩ := hC
    rw [isClassTwoExtremalTree_def] at hG
    obtain ⟨k, r, t, hk, hrk, mult, hr1, ht1, _, _, ⟨iso⟩⟩ := hG
    have hcard := Fintype.card_congr iso.toEquiv
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_sigma,
      Fintype.card_option] at hcard
    let d : Fin (n - 2) := ⟨3 * k, by omega⟩
    let pos : Fin (d.val + 1) := ⟨3 * r, by dsimp [d]; omega⟩
    let a : Fin (d.val + 2) → ℕ := Fin.cons (t - 1) mult
    have ha : ∑ i : Fin (d.val + 2), a i = n - 3 - d.val := by
      rw [Fin.sum_univ_succ]; simp only [a, Fin.cons_zero, Fin.cons_succ, d]; omega
    let x : Dom := ⟨d, pos, ⟨a, ha⟩⟩
    refine ⟨x, Quotient.sound ?_⟩
    let hstar : starGraph (none : Option (Fin (x.2.2.1 0 + 1))) ≃g
        starGraph (none : Option (Fin t)) :=
      starGraphOptionEquivIso (by simp [x, a]; omega)
    let hp : attachPendants (pathGraph (x.1.val + 1)) (fun i ↦ x.2.2.1 i.succ) ≃g
        attachPendants (pathGraph (3 * k + 1)) mult :=
      SimpleGraph.Iso.refl
    have hbg : graphOf x ≃g classTwoStarTree k r t (by omega) mult :=
      bridgeJoinIsoOfEq hp hstar rfl rfl
    exact ⟨((mapIsoOfEquiv (graphOf x) (Fintype.equivFinOfCardEq (cardEq x))).symm.trans
      (hbg.trans iso.symm))⟩
  refine (card_le_of_cover_unlabeled Φ hcover).trans_eq ?_
  have : ∀ d : Fin (n - 2),
      Fintype {a : Fin (d.val + 2) → ℕ // ∑ i : Fin (d.val + 2), a i = n - 3 - d.val} :=
    fun d ↦ Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hstep :
      ∑ d : Fin (n - 2), Fintype.card (Fin (d.val + 1) ×
        {a : Fin (d.val + 2) → ℕ // ∑ i : Fin (d.val + 2), a i = n - 3 - d.val}) =
      ∑ d ∈ Finset.range (n - 2), (n - 2) * (n - 3).choose d := by
    calc ∑ d : Fin (n - 2), Fintype.card (Fin (d.val + 1) ×
            {a : Fin (d.val + 2) → ℕ // ∑ i : Fin (d.val + 2), a i = n - 3 - d.val})
        = ∑ d : Fin (n - 2), (d.val + 1) * (n - 2).choose (d.val + 1) := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have hd := d.isLt
          rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card, natCard_weakComp]
          congr 2; omega
      _ = ∑ d ∈ Finset.range (n - 2), (d + 1) * (n - 2).choose (d + 1) :=
          Fin.sum_univ_eq_sum_range (fun d ↦ (d + 1) * (n - 2).choose (d + 1)) (n - 2)
      _ = ∑ d ∈ Finset.range (n - 2), (n - 2) * (n - 3).choose d := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          have hm : n - 3 + 1 = n - 2 := by omega
          simpa [hm] using mul_choose_succ_eq (n - 3) d
  rw [hstep, ← Finset.mul_sum, show n - 2 = (n - 3) + 1 by omega, Nat.sum_range_choose]

/-- **Combined Class (i) + Class (ii) bound (Lemma 5.1, line 809)**: for every $n \ge 3$, the
number of unlabeled $n$-vertex graphs belonging to Class (i) or Class (ii) is at most
$(n + 2) 2^{n - 3}$. -/
theorem unlabeledCount_classOne_or_classTwo_le {n : ℕ} (hn : 3 ≤ n) :
    unlabeledCount (fun C ↦ IsUnlabeledClassOne C ∨ IsUnlabeledClassTwo C) n ≤
      (n + 2) * 2 ^ (n - 3) := by
  classical
  have hunion :
      unlabeledCount (fun C ↦ IsUnlabeledClassOne C ∨ IsUnlabeledClassTwo C) n ≤
        unlabeledCount IsUnlabeledClassOne n + unlabeledCount IsUnlabeledClassTwo n := by
    simp only [unlabeledCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hsub : (Finset.univ.filter fun C : UnlabeledGraph n ↦
          IsUnlabeledClassOne C ∨ IsUnlabeledClassTwo C) ⊆
        (Finset.univ.filter fun C : UnlabeledGraph n ↦ IsUnlabeledClassOne C) ∪
          (Finset.univ.filter fun C : UnlabeledGraph n ↦ IsUnlabeledClassTwo C) := by
      intro C hC; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hC ⊢
      exact hC
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 := unlabeledCount_isUnlabeledClassOne_le (by omega : 1 ≤ n)
  have h2 := unlabeledCount_isUnlabeledClassTwo_le hn
  have hpow : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
    rw [show n - 1 = (n - 3) + 2 by omega, pow_add]; ring
  have hcomb : 4 * 2 ^ (n - 3) + (n - 2) * 2 ^ (n - 3) = (n + 2) * 2 ^ (n - 3) := by
    rw [← add_mul]; congr 1; omega
  omega

/-! ### 3. Asymptotic Derivation from Exponential Counting Bounds -/

/-- **Theorem 1.5 asymptotic step (lines 822–828)**: combining the counting upper bound
$|\mathcal{T}_n^*| \le (n + 2) 2^{n - 3}$ ($n \ge 3$) with an exponential lower bound
$|\mathcal{T}_n| \ge \frac{1}{10} (21/10)^{n - 6}$ ($n \ge 6$) yields
$|\mathcal{T}_n^*| / |\mathcal{T}_n| \to 0$. -/
theorem tendsto_extremal_div_treeCount_of_exp_bounds
    (hupper : ∀ n : ℕ, 3 ≤ n → unlabeledExtremalTreeCount n ≤ (n + 2) * 2 ^ (n - 3))
    (hlower : ∀ n : ℕ, 6 ≤ n →
      (1 / 10 : ℝ) * (21 / 10 : ℝ) ^ (n - 6) ≤ (unlabeledTreeCount n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (unlabeledExtremalTreeCount n : ℝ) / (unlabeledTreeCount n : ℝ))
      Filter.atTop (nhds 0) := by
  have hr_nonneg : (0 : ℝ) ≤ 20 / 21 := by norm_num
  have hr_lt_one : (20 / 21 : ℝ) < 1 := by norm_num
  have hcore : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * (20 / 21 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1 hr_nonneg hr_lt_one
  let C : ℝ := (5 / 2 : ℝ) * (21 / 10 : ℝ) ^ 6
  refine squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) ?_
    (by simpa using hcore.const_mul C)
  filter_upwards [Filter.eventually_ge_atTop 6] with n hn
  have hlow : (1 / 10 : ℝ) * (21 / 10 : ℝ) ^ (n - 6) ≤ (unlabeledTreeCount n : ℝ) :=
    hlower n hn
  have hlow_pos : (0 : ℝ) < (1 / 10 : ℝ) * (21 / 10 : ℝ) ^ (n - 6) := by positivity
  have hup : (unlabeledExtremalTreeCount n : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 3) := by
    exact_mod_cast hupper n (by omega)
  have hdiv : (unlabeledExtremalTreeCount n : ℝ) / (unlabeledTreeCount n : ℝ) ≤
      (((n + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 3)) / ((1 / 10 : ℝ) * (21 / 10 : ℝ) ^ (n - 6)) :=
    calc (unlabeledExtremalTreeCount n : ℝ) / (unlabeledTreeCount n : ℝ)
        ≤ (((n + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 3)) / (unlabeledTreeCount n : ℝ) :=
          div_le_div_of_nonneg_right hup (Nat.cast_nonneg _)
      _ ≤ (((n + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 3)) / ((1 / 10 : ℝ) * (21 / 10 : ℝ) ^ (n - 6)) :=
          div_le_div_of_nonneg_left (by positivity) hlow_pos hlow
  have hpow2 : (2 : ℝ) ^ (n - 3) = (2 : ℝ) ^ n / 8 := by
    have h : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 3) * (2 : ℝ) ^ 3 := by
      rw [← pow_add, show n - 3 + 3 = n by omega]
    linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
  have hpow21 : (21 / 10 : ℝ) ^ (n - 6) = (21 / 10 : ℝ) ^ n / (21 / 10 : ℝ) ^ 6 := by
    have h : (21 / 10 : ℝ) ^ (n - 6) * (21 / 10 : ℝ) ^ 6 = (21 / 10 : ℝ) ^ n := by
      rw [← pow_add, show n - 6 + 6 = n by omega]
    exact eq_div_of_mul_eq (by norm_num) h
  have hadd : ((n + 2 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    have : n + 2 ≤ 2 * n := by omega
    exact_mod_cast this
  have hmaj : (((n + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 3)) /
      ((1 / 10 : ℝ) * (21 / 10 : ℝ) ^ (n - 6)) ≤ C * ((n : ℝ) * (20 / 21 : ℝ) ^ n) := by
    rw [hpow2, hpow21]
    have hden_pos : (0 : ℝ) < (1 / 10 : ℝ) * ((21 / 10 : ℝ) ^ n / (21 / 10 : ℝ) ^ 6) := by
      positivity
    calc (((n + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ n / 8)) /
          ((1 / 10 : ℝ) * ((21 / 10 : ℝ) ^ n / (21 / 10 : ℝ) ^ 6))
        ≤ ((2 * (n : ℝ)) * ((2 : ℝ) ^ n / 8)) /
            ((1 / 10 : ℝ) * ((21 / 10 : ℝ) ^ n / (21 / 10 : ℝ) ^ 6)) := by
          gcongr
      _ = C * ((n : ℝ) * (20 / 21 : ℝ) ^ n) := by
          have h21_ne : (21 / 10 : ℝ) ^ n ≠ 0 := by positivity
          have h20 : (20 / 21 : ℝ) ^ n = (2 : ℝ) ^ n / (21 / 10 : ℝ) ^ n := by
            rw [← div_pow]
            norm_num
          rw [h20]
          dsimp only [C]
          field_simp [h21_ne]
          ring
  exact hdiv.trans hmaj

/-- **Corollary 5.3 asymptotic step (lines 830–841)**: given the counting upper bound
$|\mathcal{T}_n^*| \le (n + 2) 2^{n - 3}$ ($n \ge 3$) and an exponential lower bound
$|\mathcal{T}_n| \ge \frac{1}{10} (21/10)^{n - 6}$ ($n \ge 6$), almost all unlabeled trees
satisfy $m_T[0,1) \ge \lceil(d(T)+1)/3\rceil + 1$. -/
theorem tendsto_plus_one_div_treeCount_of_exp_bounds
    (hupper : ∀ n : ℕ, 3 ≤ n → unlabeledExtremalTreeCount n ≤ (n + 2) * 2 ^ (n - 3))
    (hlower : ∀ n : ℕ, 6 ≤ n →
      (1 / 10 : ℝ) * (21 / 10 : ℝ) ^ (n - 6) ≤ (unlabeledTreeCount n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦
        (unlabeledCount
          (fun C ↦ IsUnlabeledTree C ∧
            liftUnlabeled (fun T ↦ ceilDivThree T.diam + 1 ≤ lapCountLtOne T) C) n : ℝ) /
          (unlabeledTreeCount n : ℝ))
      Filter.atTop (nhds 1) := by
  have hP_iso : ∀ {n : ℕ} {G H : SimpleGraph (Fin n)}, G ≃g H →
      (ceilDivThree G.diam + 1 ≤ lapCountLtOne G ↔ ceilDivThree H.diam + 1 ≤ lapCountLtOne H) :=
    fun e ↦ by rw [Iso.diam_eq e, Iso.lapCountLtOne_eq e]
  have hpart : ∀ n : ℕ,
      unlabeledCount (fun C ↦ IsUnlabeledTree C ∧
          liftUnlabeled (fun T ↦ ceilDivThree T.diam + 1 ≤ lapCountLtOne T) C) n +
        unlabeledExtremalTreeCount n = unlabeledTreeCount n := by
    intro n
    have hcompl :
        unlabeledCount (fun C ↦ IsUnlabeledTree C ∧
            ¬ liftUnlabeled (fun T ↦ ceilDivThree T.diam + 1 ≤ lapCountLtOne T) C) n =
          unlabeledExtremalTreeCount n := by
      rw [unlabeledExtremalTreeCount_def]
      refine unlabeledCount_congr fun C ↦ ?_
      refine Quotient.inductionOn C fun G ↦ ?_
      rw [isUnlabeledTree_iff, isUnlabeledExtremalTree_iff,
        liftUnlabeled_mk (fun e ↦ e.isTree_iff),
        liftUnlabeled_mk (fun e ↦ hP_iso e),
        liftUnlabeled_mk (fun e ↦ Iso.isExtremalLapTree_iff e),
        isExtremalLapTree_iff]
      constructor
      · rintro ⟨hT, hnot⟩
        have hle := ceilDivThree_diam_le_lapCountLtOne hT
        exact ⟨hT, by omega⟩
      · rintro ⟨hT, heq⟩
        exact ⟨hT, by omega⟩
    rw [← hcompl, unlabeledTreeCount_def]
    exact unlabeledCount_inter_add_sdiff IsUnlabeledTree
      (liftUnlabeled fun T ↦ ceilDivThree T.diam + 1 ≤ lapCountLtOne T) n
  have hzero := tendsto_extremal_div_treeCount_of_exp_bounds hupper hlower
  have h1 : Filter.Tendsto
      (fun n : ℕ ↦ 1 - (unlabeledExtremalTreeCount n : ℝ) / (unlabeledTreeCount n : ℝ))
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hzero
  have hpos_tree : ∀ᶠ n : ℕ in Filter.atTop, (unlabeledTreeCount n : ℝ) ≠ 0 := by
    filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    have hlow := hlower n hn
    have hlow_pos : (0 : ℝ) < (1 / 10 : ℝ) * (21 / 10 : ℝ) ^ (n - 6) := by positivity
    linarith
  refine h1.congr' ?_
  filter_upwards [hpos_tree] with n hne
  have hcast :
      (unlabeledCount (fun C ↦ IsUnlabeledTree C ∧
        liftUnlabeled (fun T ↦ ceilDivThree T.diam + 1 ≤ lapCountLtOne T) C) n : ℝ) +
        (unlabeledExtremalTreeCount n : ℝ) = (unlabeledTreeCount n : ℝ) := by
    exact_mod_cast hpart n
  field_simp [hne]
  linarith

end Papers.arxiv_2610_06899
