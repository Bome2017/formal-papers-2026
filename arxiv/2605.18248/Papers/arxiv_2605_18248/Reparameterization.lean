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

public import Papers.arxiv_2605_18248.ReparamOps
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange

/-!
# Computability of Minimal Reparameterizations and Theorem 4.1

This module formalizes Proposition 4.10, Remark 4.11 (`rem:canonical-reparameterization`), and
Theorem 4.1 (`thm:m-dim-reparam`) of Alexander Rabinovich, "Decidability of MSO Reparameterization
over Countable Chains" (`arXiv:2605.18248`).

## Main definitions

- `Papers.arxiv_2605_18248.idReparamFormula`: trivial identity coordinate reparameterization.
- `Papers.arxiv_2605_18248.satOrderedDisjuncts`: computable list of countable-satisfiable
  ordered-type disjuncts of a positive-arity MSO formula across all variable orderings.
- `Papers.arxiv_2605_18248.computeMinimalReparamUniv`, `computeMinimalReparam`: computable
  algorithms constructing minimal functional coordinate reparameterizations over all countable
  chains and over any MSO-definable class (Proposition 4.10 & Remark 4.11).
- `Papers.arxiv_2605_18248.decideBoundedPreimageReparam`, `constructMReparam`: computable
  decision procedure and effective constructor for Theorem 4.1 (`thm:m-dim-reparam`).

## Main results

- `Papers.arxiv_2605_18248.computeMinimalReparam_spec`: correctness, coordinate property, and
  minimality of `computeMinimalReparam` (Proposition 4.10 & Remark 4.11).
- `Papers.arxiv_2605_18248.thm_m_dim_reparam`: Theorem 4.1 (`thm:m-dim-reparam`).
- `Papers.arxiv_2605_18248.exists_allPumpable_disjunct_of_minimal`: extracts an all-pumpable
  ordered type disjunct from the image of a minimal reparameterization (used in Section 5).

## References

- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

/-! ### Computable Permutations and Variable Reindexing -/

private def insertLastPerm {n : ℕ} (i : Fin (n + 1)) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun j :=
    if h : j = Fin.last n then i
    else i.succAbove (π ⟨j.1, by
      have := j.2; have hne : j.1 ≠ n := fun he => h (Fin.ext he); omega⟩)
  invFun k :=
    if h : k = i then Fin.last n
    else (π.symm (if hlt : k.1 < i.1 then ⟨k.1, by omega⟩
      else ⟨k.1 - 1, by
        have := k.2; have hne : k.1 ≠ i.1 := fun he => h (Fin.ext he); omega⟩)).castSucc
  left_inv j := by
    by_cases h : j = Fin.last n
    · subst h; simp
    · simp only [h, ↓reduceDIte, i.succAbove_ne]
      let j' : Fin n := ⟨j.1, by
        have := j.2; have hne : j.1 ≠ n := fun he => h (Fin.ext he); omega⟩
      have hDrop : ∀ x : Fin n,
          (if hlt : (i.succAbove x).1 < i.1 then (⟨(i.succAbove x).1, by omega⟩ : Fin n)
           else ⟨(i.succAbove x).1 - 1, by
             have := (i.succAbove x).2
             have hne : (i.succAbove x).1 ≠ i.1 := fun he => i.succAbove_ne x (Fin.ext he)
             omega⟩) = x := by
        intro x
        apply Fin.ext
        simp only [Fin.succAbove]
        by_cases hlt : x.castSucc < i
        · have hlt' : x.1 < i.1 := hlt
          simp [hlt, hlt']
        · have hge : i.1 ≤ x.1 := not_lt.mp hlt
          have hnot : ¬ x.1 + 1 < i.1 := by omega
          simp [hlt, hnot]
      rw [hDrop (π j'), Equiv.symm_apply_apply]
      exact Fin.ext rfl
  right_inv k := by
    by_cases h : k = i
    · subst h; simp
    · simp only [h, ↓reduceDIte]
      have hneL : ∀ x : Fin n, x.castSucc ≠ Fin.last n := Fin.castSucc_ne_last
      simp only [hneL, ↓reduceDIte]
      let d : Fin n := if hlt : k.1 < i.1 then ⟨k.1, by omega⟩
        else ⟨k.1 - 1, by
          have := k.2; have hne : k.1 ≠ i.1 := fun he => h (Fin.ext he); omega⟩
      have hVal : (⟨(π.symm d).castSucc.1, (π.symm d).2⟩ : Fin n) = π.symm d := Fin.ext rfl
      change i.succAbove (π ⟨(π.symm d).castSucc.1, _⟩) = k
      rw [hVal, Equiv.apply_symm_apply]
      apply Fin.ext
      simp only [d, Fin.succAbove]
      have hne : k.1 ≠ i.1 := fun he => h (Fin.ext he)
      by_cases hlt : k.1 < i.1
      · have hlt' : k < i := Fin.mk_lt_mk.mpr hlt
        simp [hlt, hlt']
      · have hnot : ¬ (⟨k.1 - 1, by have := k.2; omega⟩ : Fin n).castSucc < i := by
          change ¬ k.1 - 1 < i.1; omega
        simp only [hlt, ↓reduceDIte, hnot, ↓reduceIte, Fin.val_succ]
        omega

/-- Computable complete list of all permutations of `Fin n`. -/
private def allPerms : (n : ℕ) → List (Equiv.Perm (Fin n))
  | 0 => [Equiv.refl (Fin 0)]
  | n + 1 => (List.finRange (n + 1)).flatMap fun i => (allPerms n).map (insertLastPerm i)

private theorem mem_allPerms : ∀ {n : ℕ} (π : Equiv.Perm (Fin n)), π ∈ allPerms n
  | 0, π => by
      simp only [allPerms, List.mem_singleton]
      ext i; exact i.elim0
  | n + 1, π => by
      rw [allPerms, List.mem_flatMap]
      let i := π (Fin.last n)
      let f : Fin n → Fin n := fun j =>
        let k := π j.castSucc
        if hlt : k.1 < i.1 then ⟨k.1, by omega⟩
        else ⟨k.1 - 1, by
          have hk : k ≠ i := fun h => Fin.castSucc_ne_last j (π.injective h)
          have hne : k.1 ≠ i.1 := fun he => hk (Fin.ext he)
          have := k.2; omega⟩
      have hfInj : Function.Injective f := by
        intro j₁ j₂ hEq
        have h1 : π j₁.castSucc ≠ i := fun h => Fin.castSucc_ne_last j₁ (π.injective h)
        have h2 : π j₂.castSucc ≠ i := fun h => Fin.castSucc_ne_last j₂ (π.injective h)
        have h1' : (π j₁.castSucc).1 ≠ i.1 := fun he => h1 (Fin.ext he)
        have h2' : (π j₂.castSucc).1 ≠ i.1 := fun he => h2 (Fin.ext he)
        have hVal := congrArg Fin.val hEq
        dsimp only [f] at hVal
        have hEqK : (π j₁.castSucc).1 = (π j₂.castSucc).1 := by
          by_cases c1 : (π j₁.castSucc).1 < i.1 <;> by_cases c2 : (π j₂.castSucc).1 < i.1
          · simp only [c1, c2, ↓reduceDIte] at hVal; exact hVal
          · simp only [c1, c2, ↓reduceDIte] at hVal; omega
          · simp only [c1, c2, ↓reduceDIte] at hVal; omega
          · simp only [c1, c2, ↓reduceDIte] at hVal; omega
        exact Fin.castSucc_injective n (π.injective (Fin.ext hEqK))
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfInj)
      refine ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨σ, mem_allPerms σ, ?_⟩⟩
      ext j
      simp only [insertLastPerm, Equiv.coe_fn_mk]
      by_cases hj : j = Fin.last n
      · subst hj; simp [i]
      · simp only [hj, ↓reduceDIte]
        have hjlt : j.1 < n := by
          have := j.2; have hne : j.1 ≠ n := fun he => hj (Fin.ext he); omega
        let j' : Fin n := ⟨j.1, hjlt⟩
        have hCast : j'.castSucc = j := Fin.ext rfl
        have hπEq : π j'.castSucc = π j := congrArg π hCast
        have hfEq : f j' =
            if hlt : (π j).1 < i.1 then ⟨(π j).1, by omega⟩
            else ⟨(π j).1 - 1, by
              have hne : (π j).1 ≠ i.1 := fun he => hj (π.injective (Fin.ext he))
              have := (π j).2; omega⟩ := by
          apply Fin.ext
          dsimp only [f]
          have hValEq : (π j'.castSucc).1 = (π j).1 := congrArg Fin.val hπEq
          by_cases hlt : (π j).1 < i.1
          · simp only [hValEq, hlt, ↓reduceDIte]
          · simp only [hValEq, hlt, ↓reduceDIte]
        change (i.succAbove (f j')).1 = (π j).1
        rw [hfEq]
        have hne : (π j).1 ≠ i.1 := fun he => hj (π.injective (Fin.ext he))
        simp only [Fin.succAbove]
        by_cases hlt : (π j).1 < i.1
        · have hlt' : π j < i := Fin.mk_lt_mk.mpr hlt
          simp [hlt, hlt']
        · have hnot : ¬ (⟨(π j).1 - 1, by have := (π j).2; omega⟩ : Fin n).castSucc < i := by
            change ¬ (π j).1 - 1 < i.1; omega
          simp only [hlt, ↓reduceDIte, hnot, ↓reduceIte, Fin.val_succ]
          omega

/-- Any injective tuple `a : Fin n → α` into a linear order can be sorted into a strictly
increasing tuple by some permutation `π : Equiv.Perm (Fin n)`. -/
private theorem exists_perm_strictMono {α : Type*} [LinearOrder α] {n : ℕ}
    (a : Fin n → α) (hInj : Function.Injective a) :
    ∃ π : Equiv.Perm (Fin n), StrictMono (a ∘ π) := by
  classical
  let S : Finset α := Finset.univ.image a
  have hCard : S.card = n := by
    rw [Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fin]
  let eS : Fin n ≃o S := S.orderIsoOfFin hCard
  have hEx : ∀ i : Fin n, ∃ j : Fin n, a j = (eS i).1 := by
    intro i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (eS i).2
    exact ⟨j, hj⟩
  choose f hf using hEx
  have hfInj : Function.Injective f := by
    intro i₁ i₂ hEq
    apply eS.injective
    apply Subtype.ext
    rw [← hf i₁, ← hf i₂, hEq]
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfInj)
  refine ⟨π, fun i₁ i₂ hlt => ?_⟩
  change a (f i₁) < a (f i₂)
  rw [hf i₁, hf i₂]
  exact eS.strictMono hlt

/-- Reindexing a `d`-dimensional coordinate reparameterization along an input permutation `π`. -/
private def permDomainReparam {k m d : ℕ} (π : Equiv.Perm (Fin m))
    (G : ChainMSOFormula k (m + d) 0) : ChainMSOFormula k (m + d) 0 :=
  ChainMSOFormula.reindex
    (Fin.addCases (fun i => Fin.castAdd d (π i)) (Fin.natAdd m)) Fin.elim0 G

private theorem realize_permDomainReparam {k m d : ℕ} {M : Chain.{0} k}
    (π : Equiv.Perm (Fin m)) (G : ChainMSOFormula k (m + d) 0)
    (a : Fin m → M.carrier) (b : Fin d → M.carrier) :
    (permDomainReparam π G).Realize M (Fin.append a b) Fin.elim0 ↔
      G.Realize M (Fin.append (a ∘ π) b) Fin.elim0 := by
  rw [permDomainReparam, ChainMSOFormula.realize_reindex]
  have h1 : Fin.append a b ∘ Fin.addCases (fun i => Fin.castAdd d (π i)) (Fin.natAdd m) =
      Fin.append (a ∘ π) b := by
    funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  have h2 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
    funext j; exact j.elim0
  rw [h1, h2]

private theorem permDomainReparam_coord {k m d : ℕ} {C : Set (CountableChain k)}
    (π : Equiv.Perm (Fin m)) {φ : ChainMSOFormula k m 0}
    {G : ChainMSOFormula k (m + d) 0}
    (hG : IsCoordReparameterization C φ d G) :
    IsCoordReparameterization C (ChainMSOFormula.reindex (⇑π) Fin.elim0 φ) d
      (permDomainReparam π G) := by
  have hE0 : ∀ {M : Chain.{0} k}, (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
    intro M; funext j; exact j.elim0
  obtain ⟨N, hN⟩ := hG.1.bounded_preimage
  refine ⟨⟨⟨fun M hM a => by
      rw [ChainMSOFormula.realize_reindex, hE0, hG.1.same_domain M hM (a ∘ π)]
      exact exists_congr fun b => (realize_permDomainReparam π G a b).symm,
    ⟨N, fun M hM b => by
      have hLe := encard_le_of_inj_into
        (A := { a | (permDomainReparam π G).Realize M.toChain (Fin.append a b) Fin.elim0 })
        (B := { a' | G.Realize M.toChain (Fin.append a' b) Fin.elim0 })
        (fun a _ => a ∘ π)
        (fun a ha => (realize_permDomainReparam π G a b).mp ha)
        (fun a₁ _ a₂ _ hEq => by
          funext i
          have hAt := congrFun hEq (π.symm i)
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hAt)
      exact le_trans hLe (hN M hM b)⟩⟩,
    fun M hM a b₁ b₂ h₁ h₂ =>
      hG.1.functional M hM (a ∘ π) b₁ b₂
        ((realize_permDomainReparam π G a b₁).mp h₁)
        ((realize_permDomainReparam π G a b₂).mp h₂)⟩,
    fun M hM a b hb r => by
      obtain ⟨i, hi⟩ := hG.2 M hM (a ∘ π) b ((realize_permDomainReparam π G a b).mp hb) r
      exact ⟨π i, hi⟩⟩

/-- Trivial identity coordinate reparameterization `φ(x̄) ∧ ⋀_i y_i = x_i`. -/
def idReparamFormula {k m : ℕ} (φ : ChainMSOFormula k m 0) : ChainMSOFormula k (m + m) 0 :=
  (ChainMSOFormula.reindex (Fin.castAdd m) Fin.elim0 φ).and
    (ChainMSOFormula.bigAnd ((List.finRange m).map fun i =>
      ChainMSOFormula.eq (Fin.natAdd m i) (Fin.castAdd m i)))

theorem idReparamFormula_coord {k m : ℕ} (C : Set (CountableChain k))
    (φ : ChainMSOFormula k m 0) :
    IsCoordReparameterization C φ m (idReparamFormula φ) := by
  have hReal : ∀ (M : CountableChain k) (a b : Fin m → M.carrier),
      (idReparamFormula φ).Realize M.toChain (Fin.append a b) Fin.elim0 ↔
        φ.Realize M.toChain a Fin.elim0 ∧ b = a := by
    intro M a b
    rw [idReparamFormula, ChainMSOFormula.realize_and, realize_castAdd_reindex,
      ChainMSOFormula.realize_bigAnd]
    simp only [List.mem_map, List.mem_finRange, true_and]
    refine and_congr Iff.rfl ⟨fun h => funext fun i => ?_, ?_⟩
    · have hi := h _ ⟨i, rfl⟩
      simpa only [ChainMSOFormula.realize_eq, Fin.append_right, Fin.append_left] using hi
    · rintro rfl _ ⟨i, rfl⟩
      simp only [ChainMSOFormula.realize_eq, Fin.append_right, Fin.append_left]
  refine ⟨⟨⟨fun M _ a => by
      constructor
      · intro hφ; exact ⟨a, (hReal M a a).mpr ⟨hφ, rfl⟩⟩
      · rintro ⟨b, hb⟩; exact ((hReal M a b).mp hb).1,
    ⟨1, fun M _ b => by
      have hSub : { a | (idReparamFormula φ).Realize M.toChain (Fin.append a b) Fin.elim0 } ⊆
          ({b} : Set (Fin m → M.carrier)) := by
        intro a ha; exact ((hReal M a b).mp ha).2.symm
      calc _ ≤ ({b} : Set (Fin m → M.carrier)).encard := Set.encard_le_encard hSub
        _ = 1 := Set.encard_singleton b⟩⟩,
    fun M _ a b₁ b₂ h₁ h₂ => ((hReal M a b₁).mp h₁).2.trans ((hReal M a b₂).mp h₂).2.symm⟩,
    fun M _ a b hb j => ⟨j, congrFun ((hReal M a b).mp hb).2 j⟩⟩

/-- For `i < j : Fin (m + 1)`, `elimCoordFormula (φ ∧ x_i = x_j) j` is an `m`-dimensional
functional coordinate reparameterization of `φ ∧ x_i = x_j` with preimage bound `1`. -/
private theorem eqPair_elimCoord_coord {k m : ℕ} (φ : ChainMSOFormula k (m + 1) 0)
    (i j : Fin (m + 1)) (hij : i < j) :
    IsCoordReparameterization Set.univ (φ.and (ChainMSOFormula.eq i j)) m
      (elimCoordFormula (φ.and (ChainMSOFormula.eq i j)) j) := by
  let i' : Fin m := ⟨i.1, by have := j.2; omega⟩
  have hi' : j.succAbove i' = i := by
    apply Fin.ext
    have hlt : i'.castSucc < j := Fin.mk_lt_mk.mpr hij
    simp only [Fin.succAbove, hlt, ↓reduceIte, Fin.val_castSucc, i']
  refine ⟨⟨⟨fun M _ a => by
      constructor
      · intro h
        exact ⟨fun r => a (j.succAbove r),
          (realize_elimCoordFormula _ j M.toChain a _).mpr ⟨h, fun _ => rfl⟩⟩
      · rintro ⟨b, hb⟩
        exact ((realize_elimCoordFormula _ j M.toChain a b).mp hb).1,
    ⟨1, fun M _ b => by
      let a₀ : Fin (m + 1) → M.carrier := fun r =>
        if h : r = j then b i'
        else b (if hlt : r.1 < j.1 then ⟨r.1, by omega⟩
          else ⟨r.1 - 1, by
            have := r.2; have hne' : r.1 ≠ j.1 := fun he => h (Fin.ext he); omega⟩)
      have hSub : { a | (elimCoordFormula (φ.and (ChainMSOFormula.eq i j)) j).Realize
          M.toChain (Fin.append a b) Fin.elim0 } ⊆ ({a₀} : Set (Fin (m + 1) → M.carrier)) := by
        intro a ha
        obtain ⟨hAnd, hAgree⟩ := (realize_elimCoordFormula _ j M.toChain a b).mp ha
        have hEqij : a i = a j := (ChainMSOFormula.realize_and.mp hAnd).2
        simp only [Set.mem_singleton_iff]
        funext r
        by_cases hr : r = j
        · subst hr
          have hbi' : b i' = a i := by rw [← hi']; exact hAgree i'
          simp [a₀, hbi', hEqij]
        · simp only [a₀, hr, ↓reduceDIte]
          let r' : Fin m := if hlt : r.1 < j.1 then ⟨r.1, by omega⟩
            else ⟨r.1 - 1, by
              have := r.2; have hne' : r.1 ≠ j.1 := fun he => hr (Fin.ext he); omega⟩
          have hrSA : j.succAbove r' = r := by
            apply Fin.ext
            simp only [r', Fin.succAbove]
            have hne' : r.1 ≠ j.1 := fun he => hr (Fin.ext he)
            by_cases hlt : r.1 < j.1
            · have hlt' : r < j := Fin.mk_lt_mk.mpr hlt
              simp [hlt, hlt']
            · have hnot : ¬ (⟨r.1 - 1, by have := r.2; omega⟩ : Fin m).castSucc < j := by
                change ¬ r.1 - 1 < j.1; omega
              simp only [hlt, ↓reduceDIte, hnot, ↓reduceIte, Fin.val_succ]; omega
          exact (hrSA ▸ (hAgree r')).symm
      calc _ ≤ ({a₀} : Set (Fin (m + 1) → M.carrier)).encard := Set.encard_le_encard hSub
        _ = 1 := Set.encard_singleton a₀⟩⟩,
    fun M _ a b₁ b₂ h₁ h₂ => by
      have ha₁ := ((realize_elimCoordFormula _ j M.toChain a b₁).mp h₁).2
      have ha₂ := ((realize_elimCoordFormula _ j M.toChain a b₂).mp h₂).2
      funext r; exact (ha₁ r).trans (ha₂ r).symm⟩,
    fun M _ a b hb r => ⟨j.succAbove r, ((realize_elimCoordFormula _ j M.toChain a b).mp hb).2 r⟩⟩

/-! ### Ordered-Type Disjuncts and Proposition 4.10 -/

/-- Computable list of all countable-satisfiable `(π, τ)` ordered-type disjuncts of
`φ : ChainMSOFormula k (m + 1) 0` at rank `r = max 2 (φ.qr + 2)`. Here `φ_π = reindex π.symm φ`,
so `orderedTypeFormula τ (a ∘ π)` implies `φ(a)`. -/
def satOrderedDisjuncts {k m : ℕ} (φ : ChainMSOFormula k (m + 1) 0) :
    List (Equiv.Perm (Fin (m + 1)) ×
      (Fin (m + 2) → MSOType k (max 2 (φ.qr + 2)) 0 0)) :=
  let r := max 2 (φ.qr + 2)
  have hr2 : 2 ≤ r := le_max_left _ _
  (allPerms (m + 1)).flatMap fun π =>
    let φπ : ChainMSOFormula k (m + 1) 0 := ChainMSOFormula.reindex (fun i => π.symm i) Fin.elim0 φ
    have hqr : φπ.qr + 2 ≤ r := by rw [ChainMSOFormula.qr_reindex]; exact le_max_right _ _
    ((localNormalFormTuples φπ r hqr).filter fun τ =>
      decide (τ 0 ∈ countableTypes k r ∧
        ∀ i : Fin (m + 1), τ i.succ ∈ hasMinCountableTypes k r hr2)).map fun τ => (π, τ)

theorem mem_satOrderedDisjuncts_spec {k m : ℕ} {φ : ChainMSOFormula k (m + 1) 0}
    {π : Equiv.Perm (Fin (m + 1))} {τ : Fin (m + 2) → MSOType k (max 2 (φ.qr + 2)) 0 0}
    (hMem : (π, τ) ∈ satOrderedDisjuncts φ) :
    τ 0 ∈ countableTypes k (max 2 (φ.qr + 2)) ∧
    (∀ i : Fin (m + 1), τ i.succ ∈ hasMinCountableTypes k (max 2 (φ.qr + 2)) (le_max_left _ _)) ∧
    (∀ (M : CountableChain k) (a : Fin (m + 1) → M.carrier),
      (orderedTypeFormula τ).Realize M.toChain a Fin.elim0 →
      φ.Realize M.toChain (a ∘ π.symm) Fin.elim0) := by
  let r := max 2 (φ.qr + 2)
  simp only [satOrderedDisjuncts, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq] at hMem
  obtain ⟨π', _, τ', ⟨hLnf, hτ0, hτs⟩, hπEq, hτEq⟩ := hMem
  subst hπEq; subst hτEq
  refine ⟨hτ0, hτs, fun M a hOrd => ?_⟩
  let φπ : ChainMSOFormula k (m + 1) 0 := ChainMSOFormula.reindex (fun i => π'.symm i) Fin.elim0 φ
  have hqr : φπ.qr + 2 ≤ r := by rw [ChainMSOFormula.qr_reindex]; exact le_max_right _ _
  have hφπ : φπ.Realize M.toChain a Fin.elim0 :=
    ((realize_localNormalForm_iff_exists φπ r hqr M.toChain a).mpr ⟨τ', hLnf, hOrd⟩).1
  rw [ChainMSOFormula.realize_reindex] at hφπ
  have h2 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
    funext j; exact j.elim0
  rw [h2] at hφπ
  exact hφπ

private theorem satOrderedDisjuncts_complete {k m : ℕ} (φ : ChainMSOFormula k (m + 1) 0)
    (M : CountableChain k) (a : Fin (m + 1) → M.carrier)
    (hInj : Function.Injective a) (hφ : φ.Realize M.toChain a Fin.elim0) :
    ∃ p ∈ satOrderedDisjuncts φ,
      (orderedTypeFormula p.2).Realize M.toChain (a ∘ p.1) Fin.elim0 := by
  let r := max 2 (φ.qr + 2)
  have hr2 : 2 ≤ r := le_max_left _ _
  obtain ⟨π, hMono⟩ := exists_perm_strictMono a hInj
  let φπ : ChainMSOFormula k (m + 1) 0 := ChainMSOFormula.reindex (fun i => π.symm i) Fin.elim0 φ
  have hqr : φπ.qr + 2 ≤ r := by rw [ChainMSOFormula.qr_reindex]; exact le_max_right _ _
  have hφπ : φπ.Realize M.toChain (a ∘ π) Fin.elim0 := by
    rw [ChainMSOFormula.realize_reindex]
    have h1 : (a ∘ π) ∘ (fun i => π.symm i) = a := by funext i; simp
    have h2 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
      funext j; exact j.elim0
    rw [h1, h2]
    exact hφ
  obtain ⟨τ, hτLnf, hOrd⟩ :=
    (realize_localNormalForm_iff_exists φπ r hqr M.toChain (a ∘ π)).mp ⟨hφπ, hMono⟩
  obtain ⟨_, hInt⟩ := (realize_orderedTypeFormula τ (a ∘ π)).mp hOrd
  have hτ0 : τ 0 ∈ countableTypes k r := by
    rw [mem_countableTypes_iff]
    exact ⟨M.restrict (intervalSet M.toChain (a ∘ π) 0), hInt 0⟩
  have hτs : ∀ i : Fin (m + 1), τ i.succ ∈ hasMinCountableTypes k r hr2 := by
    intro i
    rw [mem_hasMinCountableTypes_iff]
    refine ⟨M.restrict (intervalSet M.toChain (a ∘ π) i.succ), ?_, hInt i.succ⟩
    have hMinMem : (a ∘ π) i ∈ intervalSet M.toChain (a ∘ π) i.succ := by
      by_cases hlast : i.1 = m
      · have hiL : i = Fin.last m := Fin.ext hlast
        rw [hiL, Fin.succ_last, mem_intervalSet_last]
      · have h0' : i.succ.1 ≠ 0 := by simp
        have hlast' : i.succ.1 ≠ m + 1 := by simp; omega
        rw [mem_intervalSet_mid h0' hlast']
        have hEq1 : (⟨i.succ.1 - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp)
        rw [hEq1]
        exact ⟨le_refl _, hMono (Fin.mk_lt_mk.mpr (by simp))⟩
    refine ⟨⟨(a ∘ π) i, hMinMem⟩, fun ⟨z, hz⟩ hlt => ?_⟩
    by_cases hlast : i.1 = m
    · have hiL : i = Fin.last m := Fin.ext hlast
      rw [hiL, Fin.succ_last, mem_intervalSet_last] at hz
      exact not_lt.mpr hz (hiL ▸ hlt)
    · have h0' : i.succ.1 ≠ 0 := by simp
      have hlast' : i.succ.1 ≠ m + 1 := by simp; omega
      rw [mem_intervalSet_mid h0' hlast'] at hz
      have hEq1 : (⟨i.succ.1 - 1, by omega⟩ : Fin (m + 1)) = i := Fin.ext (by simp)
      rw [hEq1] at hz
      exact not_lt.mpr hz.1 hlt
  refine ⟨(π, τ), ?_, hOrd⟩
  simp only [satOrderedDisjuncts, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨π, mem_allPerms π, τ, ⟨hτLnf, hτ0, hτs⟩, rfl⟩

/-- Computable search for a non-pumpable adjacent index `i : Fin (m + 1)` in `τ`. -/
private def findNonPumpable {k q m : ℕ} (hq : 1 ≤ q)
    (τ : Fin (m + 2) → MSOType k q 0 0) : Option (Fin (m + 1)) :=
  (List.finRange (m + 1)).find? fun i => ! isPumpablePairB hq (τ i.castSucc) (τ i.succ)

private theorem findNonPumpable_eq_some {k q m : ℕ} (hq : 1 ≤ q)
    (τ : Fin (m + 2) → MSOType k q 0 0) {i : Fin (m + 1)}
    (h : findNonPumpable hq τ = some i) :
    ¬ IsPumpablePair (τ i.castSucc) (τ i.succ) := by
  have hPred := List.find?_some h
  simp only [Bool.not_eq_true'] at hPred
  intro hP
  have hT := (isPumpablePairB_iff hq (τ i.castSucc) (τ i.succ)).mpr hP
  rw [hPred] at hT
  cases hT

private theorem findNonPumpable_eq_none {k q m : ℕ} (hq : 1 ≤ q)
    (τ : Fin (m + 2) → MSOType k q 0 0) (h : findNonPumpable hq τ = none) :
    ∀ i : Fin (m + 1), IsPumpablePair (τ i.castSucc) (τ i.succ) := by
  intro i
  have hFalse := List.find?_eq_none.mp h i (List.mem_finRange i)
  simp only [Bool.not_eq_true', Bool.not_eq_false] at hFalse
  exact (isPumpablePairB_iff hq (τ i.castSucc) (τ i.succ)).mp hFalse

/-- Computable list of `m`-dimensional reduced disjuncts for `φ : ChainMSOFormula k (m + 1) 0`
(all repeated-variable pairs `i < j` plus all non-pumpable ordered type disjuncts). -/
private def reducedDisjunctList {k m : ℕ} (φ : ChainMSOFormula k (m + 1) 0) :
    List (Σ d : ℕ, ChainMSOFormula k (m + 1) 0 × ChainMSOFormula k ((m + 1) + d) 0) :=
  let r := max 2 (φ.qr + 2)
  have hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
  let eqParts : List (Σ d : ℕ, ChainMSOFormula k (m + 1) 0 × ChainMSOFormula k ((m + 1) + d) 0) :=
    (List.finRange (m + 1)).flatMap fun i =>
      ((List.finRange (m + 1)).filter (i < ·)).map fun j =>
        ⟨m, (φ.and (ChainMSOFormula.eq i j),
          elimCoordFormula (φ.and (ChainMSOFormula.eq i j)) j)⟩
  let ordParts : List (Σ d : ℕ, ChainMSOFormula k (m + 1) 0 × ChainMSOFormula k ((m + 1) + d) 0) :=
    (satOrderedDisjuncts φ).filterMap fun ⟨π, τ⟩ =>
      match findNonPumpable hr1 τ with
      | none => none
      | some i =>
          some ⟨m, (ChainMSOFormula.reindex (⇑π) Fin.elim0 (orderedTypeFormula τ),
            permDomainReparam π (elimCoordFormula (orderedTypeFormula τ) i))⟩
  eqParts ++ ordParts

private theorem reducedDisjunctList_dim_le {k m : ℕ} (φ : ChainMSOFormula k (m + 1) 0) :
    disjMaxDim (reducedDisjunctList φ) ≤ m := by
  let r := max 2 (φ.qr + 2)
  have hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
  apply disjMaxDim_le_of_forall_le
  intro p hp
  simp only [reducedDisjunctList, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_filterMap] at hp
  rcases hp with ⟨i, _, j, _, rfl⟩ | ⟨⟨π, τ⟩, _, hEq⟩
  · exact le_refl m
  · cases hF : findNonPumpable hr1 τ with
    | none => simp [hF] at hEq
    | some i =>
      simp only [hF, Option.some.injEq] at hEq
      subst hEq
      exact le_refl m

private theorem reducedDisjunctList_step {k m : ℕ} (φ : ChainMSOFormula k (m + 1) 0)
    (hNoAllPump : ∀ p ∈ satOrderedDisjuncts φ,
      findNonPumpable (le_trans (by decide : 1 ≤ 2) (le_max_left 2 (φ.qr + 2))) p.2 ≠ none) :
    IsCoordReparameterization Set.univ φ (disjMaxDim (reducedDisjunctList φ))
      (disjReparamFormula (reducedDisjunctList φ)) := by
  let r := max 2 (φ.qr + 2)
  have hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
  have hEach : ∀ p ∈ reducedDisjunctList φ,
      IsCoordReparameterization Set.univ p.2.1 p.1 p.2.2 := by
    intro p hp
    simp only [reducedDisjunctList, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_filter, List.mem_filterMap, decide_eq_true_eq] at hp
    rcases hp with ⟨i, _, j, ⟨_, hij⟩, rfl⟩ | ⟨⟨π, τ⟩, _, hEq⟩
    · exact eqPair_elimCoord_coord φ i j hij
    · cases hF : findNonPumpable hr1 τ with
      | none => simp [hF] at hEq
      | some i =>
        simp only [hF, Option.some.injEq] at hEq
        subst hEq
        exact permDomainReparam_coord π
          (decrease_dimension τ i (findNonPumpable_eq_some hr1 τ hF))
  have hBig := (lem_disj_max (reducedDisjunctList φ)).2.2 hEach
  have hEquiv : ∀ (M : CountableChain k) (a : Fin (m + 1) → M.carrier),
      φ.Realize M.toChain a Fin.elim0 ↔
        (ChainMSOFormula.bigOr ((reducedDisjunctList φ).map (fun p => p.2.1))).Realize
          M.toChain a Fin.elim0 := by
    intro M a
    rw [ChainMSOFormula.realize_bigOr]
    constructor
    · intro hφ
      by_cases hInj : Function.Injective a
      · obtain ⟨⟨π, τ⟩, hMem, hOrd⟩ := satOrderedDisjuncts_complete φ M a hInj hφ
        cases hF : findNonPumpable hr1 τ with
        | none => exact (hNoAllPump (π, τ) hMem hF).elim
        | some i =>
          refine ⟨ChainMSOFormula.reindex (⇑π) Fin.elim0 (orderedTypeFormula τ), ?_, ?_⟩
          · rw [List.mem_map]
            refine ⟨⟨m, (ChainMSOFormula.reindex (⇑π) Fin.elim0 (orderedTypeFormula τ),
              permDomainReparam π (elimCoordFormula (orderedTypeFormula τ) i))⟩, ?_, rfl⟩
            simp only [reducedDisjunctList, List.mem_append, List.mem_filterMap]
            exact Or.inr ⟨(π, τ), hMem, by simp [hF]⟩
          · rw [ChainMSOFormula.realize_reindex]
            have hE0 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
              funext j; exact j.elim0
            rw [hE0]
            exact hOrd
      · rw [Function.not_injective_iff] at hInj
        obtain ⟨i₁, i₂, hEq, hNe⟩ := hInj
        have ⟨i, j, hij, hEq'⟩ : ∃ i j : Fin (m + 1), i < j ∧ a i = a j := by
          rcases lt_or_gt_of_ne hNe with hlt | hgt
          · exact ⟨i₁, i₂, hlt, hEq⟩
          · exact ⟨i₂, i₁, hgt, hEq.symm⟩
        refine ⟨φ.and (ChainMSOFormula.eq i j), ?_,
          ChainMSOFormula.realize_and.mpr ⟨hφ, hEq'⟩⟩
        rw [List.mem_map]
        refine ⟨⟨m, (φ.and (ChainMSOFormula.eq i j),
          elimCoordFormula (φ.and (ChainMSOFormula.eq i j)) j)⟩, ?_, rfl⟩
        simp only [reducedDisjunctList, List.mem_append, List.mem_flatMap, List.mem_map,
          List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        exact Or.inl ⟨i, j, hij, rfl⟩
    · rintro ⟨_, hMemMap, hReal⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hMemMap
      simp only [reducedDisjunctList, List.mem_append, List.mem_flatMap, List.mem_map,
        List.mem_filter, List.mem_filterMap] at hp
      rcases hp with ⟨i, _, j, _, rfl⟩ | ⟨⟨π, τ⟩, hMem, hEq⟩
      · exact (ChainMSOFormula.realize_and.mp hReal).1
      · cases hF : findNonPumpable hr1 τ with
        | none => simp [hF] at hEq
        | some i =>
          simp only [hF, Option.some.injEq] at hEq
          subst hEq
          rw [ChainMSOFormula.realize_reindex] at hReal
          have hE0 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
            funext j; exact j.elim0
          rw [hE0] at hReal
          have hSpec := (mem_satOrderedDisjuncts_spec hMem).2.2 M (a ∘ π) hReal
          have hComp : (a ∘ π) ∘ π.symm = a := by funext j; simp
          rwa [hComp] at hSpec
  exact ⟨⟨⟨fun M hM a => (hEquiv M a).trans (hBig.1.same_domain M hM a),
    hBig.1.bounded_preimage⟩, hBig.1.functional⟩, hBig.2⟩

/-- Computable algorithm computing a minimal functional coordinate reparameterization of `φ`
over all countable chains (`Set.univ`), by strong recursion on arity `m` (Proposition 4.10 &
Remark 4.11 / `rem:canonical-reparameterization`). -/
def computeMinimalReparamUniv {k : ℕ} :
    (m : ℕ) → ChainMSOFormula k m 0 → Σ d : ℕ, ChainMSOFormula k (m + d) 0
  | 0, φ => ⟨0, φ⟩
  | m + 1, φ =>
      let r := max 2 (φ.qr + 2)
      have hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
      if _ : ((satOrderedDisjuncts φ).any fun p => (findNonPumpable hr1 p.2).isNone) then
        ⟨m + 1, idReparamFormula φ⟩
      else
        let L := reducedDisjunctList φ
        let D := disjMaxDim L
        let Gstep := disjReparamFormula L
        let res := computeMinimalReparamUniv D (projImageFormula Gstep)
        ⟨res.1, reparamFromProj Gstep res.2⟩
termination_by m => m
decreasing_by exact Nat.lt_succ_of_le (reducedDisjunctList_dim_le φ)

theorem computeMinimalReparamUniv_zero {k : ℕ} (φ : ChainMSOFormula k 0 0) :
    computeMinimalReparamUniv 0 φ = ⟨0, φ⟩ := by
  rw [computeMinimalReparamUniv]

theorem computeMinimalReparamUniv_spec {k : ℕ} :
    ∀ (m : ℕ) (φ : ChainMSOFormula k m 0),
      let res := computeMinimalReparamUniv m φ
      IsCoordReparameterization Set.univ φ res.1 res.2 ∧
      IsMinimalReparameterization Set.univ φ res.1 res.2
  | 0, φ => by
      rw [computeMinimalReparamUniv_zero]
      have hCoord : IsCoordReparameterization Set.univ φ 0 φ := by
        refine ⟨⟨⟨fun M _ a => by
            constructor
            · intro h; refine ⟨Fin.elim0, ?_⟩
              have hEq : Fin.append a (Fin.elim0 : Fin 0 → M.carrier) = a := by
                funext i; exact i.elim0
              rwa [hEq]
            · rintro ⟨b, hb⟩
              have hEq : Fin.append a b = a := by funext i; exact i.elim0
              rwa [hEq] at hb,
          ⟨1, fun M _ b => by
            have hSub : { a : Fin 0 → M.carrier |
                φ.Realize M.toChain (Fin.append a b) Fin.elim0 } ⊆
                ({Fin.elim0} : Set (Fin 0 → M.carrier)) := by
              intro a _; simp only [Set.mem_singleton_iff]; funext i; exact i.elim0
            calc _ ≤ ({Fin.elim0} : Set (Fin 0 → M.carrier)).encard := Set.encard_le_encard hSub
              _ = 1 := Set.encard_singleton _⟩⟩,
          fun _ _ _ _ _ _ _ => by funext j; exact j.elim0⟩,
          fun _ _ _ _ _ j => j.elim0⟩
      exact ⟨hCoord, ⟨hCoord.1, fun _ _ _ => Nat.zero_le _⟩⟩
  | m + 1, φ => by
      let r := max 2 (φ.qr + 2)
      have hr2 : 2 ≤ r := le_max_left _ _
      have hr1 : 1 ≤ r := le_trans (by decide : 1 ≤ 2) hr2
      by_cases hAny :
          ((satOrderedDisjuncts φ).any fun p => (findNonPumpable hr1 p.2).isNone) = true
      · have hEqDef : computeMinimalReparamUniv (m + 1) φ = ⟨m + 1, idReparamFormula φ⟩ := by
          rw [computeMinimalReparamUniv]
          simp only [hAny, ↓reduceDIte]
        rw [hEqDef]
        refine ⟨idReparamFormula_coord Set.univ φ,
          ⟨(idReparamFormula_coord Set.univ φ).1, fun d' G' hG' => ?_⟩⟩
        rw [List.any_eq_true] at hAny
        obtain ⟨⟨π, τ⟩, hMem, hNone⟩ := hAny
        have hNone' : findNonPumpable hr1 τ = none := Option.isNone_iff_eq_none.mp hNone
        have hPump := findNonPumpable_eq_none hr1 τ hNone'
        obtain ⟨hτ0, hτs, hImp⟩ := mem_satOrderedDisjuncts_spec hMem
        let Gτ : ChainMSOFormula k ((m + 1) + d') 0 :=
          (ChainMSOFormula.reindex (Fin.castAdd d') Fin.elim0 (orderedTypeFormula τ)).and
            (permDomainReparam π.symm G')
        have hGτRep : IsBoundedPreimageReparam Set.univ (orderedTypeFormula τ) d' Gτ := by
          obtain ⟨N, hN⟩ := hG'.bounded_preimage
          refine ⟨fun M _ a => ?_, ⟨N, fun M _ b => ?_⟩⟩
          · constructor
            · intro hOrd
              obtain ⟨b, hb⟩ := (hG'.same_domain M trivial (a ∘ π.symm)).mp (hImp M a hOrd)
              exact ⟨b, ChainMSOFormula.realize_and.mpr
                ⟨(realize_castAdd_reindex _ a b).mpr hOrd,
                 (realize_permDomainReparam π.symm G' a b).mpr hb⟩⟩
            · rintro ⟨b, hAnd⟩
              exact (realize_castAdd_reindex _ a b).mp (ChainMSOFormula.realize_and.mp hAnd).1
          · have hLe := encard_le_of_inj_into
              (A := { a | Gτ.Realize M.toChain (Fin.append a b) Fin.elim0 })
              (B := { a' | G'.Realize M.toChain (Fin.append a' b) Fin.elim0 })
              (fun a _ => a ∘ π.symm)
              (fun a ha => (realize_permDomainReparam π.symm G' a b).mp
                (ChainMSOFormula.realize_and.mp ha).2)
              (fun a₁ _ a₂ _ hEq => by
                funext i
                have hAt := congrFun hEq (π i)
                simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hAt)
            exact le_trans hLe (hN M trivial b)
        exact (lem_no_decrement hr2 τ hτ0 hτs hPump).2.1 Gτ hGτRep
      · let L := reducedDisjunctList φ
        let D := disjMaxDim L
        let Gstep := disjReparamFormula L
        let res := computeMinimalReparamUniv D (projImageFormula Gstep)
        have hEqDef : computeMinimalReparamUniv (m + 1) φ =
            ⟨res.1, reparamFromProj Gstep res.2⟩ := by
          rw [computeMinimalReparamUniv]
          simp only [hAny, Bool.false_eq_true, ↓reduceDIte, res, Gstep, D, L]
        rw [hEqDef]
        have hNoNone : ∀ p ∈ satOrderedDisjuncts φ, findNonPumpable hr1 p.2 ≠ none := by
          intro p hp hN
          apply hAny
          rw [List.any_eq_true]
          exact ⟨p, hp, Option.isNone_iff_eq_none.mpr hN⟩
        have hStep := reducedDisjunctList_step φ hNoNone
        obtain ⟨hIHCoord, hIHMin⟩ := computeMinimalReparamUniv_spec D (projImageFormula Gstep)
        have hCoord := reparamFromProj_coord hStep hIHCoord
        refine ⟨hCoord, ⟨hCoord.1, fun d' G' hG' => ?_⟩⟩
        exact hIHMin.2 d' (reparamToProj Gstep G') (reparamToProj_boundedPreimage hStep.1 hG')
termination_by m => m
decreasing_by exact Nat.lt_succ_of_le (reducedDisjunctList_dim_le φ)

/-- Computable algorithm computing a minimal functional coordinate reparameterization of `φ`
over an MSO-definable class `chainClassOf ψ` (Proposition 4.10 & Remark 4.11). -/
def computeMinimalReparam {k m : ℕ} (ψ : ChainMSOSentence k)
    (φ : ChainMSOFormula k m 0) : Σ d : ℕ, ChainMSOFormula k (m + d) 0 :=
  computeMinimalReparamUniv m (φ.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ))

/-- Proposition 4.10 & Remark 4.11 (`rem:canonical-reparameterization`): for every MSO formula
`φ(x̄)` and MSO-definable class `chainClassOf ψ`, `computeMinimalReparam ψ φ` computes a minimal
functional coordinate reparameterization of `φ` over `chainClassOf ψ`. -/
theorem computeMinimalReparam_spec {k m : ℕ} (ψ : ChainMSOSentence k)
    (φ : ChainMSOFormula k m 0) :
    let res := computeMinimalReparam ψ φ
    IsCoordReparameterization (chainClassOf ψ) φ res.1 res.2 ∧
    IsMinimalReparameterization (chainClassOf ψ) φ res.1 res.2 ∧
    minReparamDim (chainClassOf ψ) φ = res.1 := by
  let φ' := φ.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)
  obtain ⟨hCoordU, hMinU⟩ := computeMinimalReparamUniv_spec m φ'
  have hCoord := isCoordReparam_of_univ_and_sent ψ φ _ hCoordU
  have hMin : IsMinimalReparameterization (chainClassOf ψ) φ (computeMinimalReparam ψ φ).1
      (computeMinimalReparam ψ φ).2 := by
    refine ⟨hCoord.1, fun d' G' hG' => ?_⟩
    exact hMinU.2 d' (G'.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ))
      ((isBoundedPreimageReparam_classOf_iff ψ φ G').mp hG')
  exact ⟨hCoord, hMin, minReparamDim_eq_of_isMinimal hMin⟩

/-! ### Theorem 4.1 (`thm:m-dim-reparam`) -/

/-- Computable decision procedure for whether `φ(x_1, ..., x_n)` admits an `m`-dimensional
bounded-preimage reparameterization over `chainClassOf ψ` (Theorem 4.1 / `thm:m-dim-reparam`). -/
def decideBoundedPreimageReparam {k n : ℕ} (ψ : ChainMSOSentence k)
    (φ : ChainMSOFormula k n 0) (m : ℕ) : Bool :=
  match n, φ with
  | 0, φ =>
      if m = 0 then true
      else ! MSOType.evalFormula (φ.and ψ) (le_refl _) (emptyType k (φ.and ψ).qr 0)
  | _ + 1, φ => decide ((computeMinimalReparam ψ φ).1 ≤ m)

/-- Effective constructor for Theorem 4.1 (`thm:m-dim-reparam`): given `φ` of positive arity
`n = n' + 1 ≥ 1` and `decideBoundedPreimageReparam ψ φ m = true`, produces an exact `m`-dimensional
functional coordinate reparameterization of `φ` over `chainClassOf ψ`. -/
def constructMReparam {k n' : ℕ} (ψ : ChainMSOSentence k)
    (φ : ChainMSOFormula k (n' + 1) 0) (m : ℕ)
    (hDec : decideBoundedPreimageReparam ψ φ m = true) :
    ChainMSOFormula k ((n' + 1) + m) 0 :=
  padCoordReparam (of_decide_eq_true hDec) (computeMinimalReparam ψ φ).2

/-- Theorem 4.1 (`thm:m-dim-reparam`):
1. For every arity `n ≥ 0`, MSO-definable class `chainClassOf ψ`, formula `φ(x_1, ..., x_n)`, and
   target dimension `m ∈ ℕ`, `decideBoundedPreimageReparam ψ φ m` decides whether there exists an
   `m`-dimensional bounded-preimage reparameterization of `φ` over `chainClassOf ψ`.
2. Whenever the answer is positive and `n ≥ 1`, `constructMReparam ψ φ m hDec` effectively
   constructs an exact `m`-dimensional functional coordinate reparameterization of `φ` over
   `chainClassOf ψ`.
3. For all `n ≥ 0`, whenever the answer is positive, `computeMinimalReparam ψ φ` effectively
   constructs a functional coordinate reparameterization of dimension `d ≤ m`. -/
theorem thm_m_dim_reparam {k : ℕ} (ψ : ChainMSOSentence k) :
    (∀ {n : ℕ} (φ : ChainMSOFormula k n 0) (m : ℕ),
      decideBoundedPreimageReparam ψ φ m = true ↔
        ∃ G : ChainMSOFormula k (n + m) 0,
          IsBoundedPreimageReparam (chainClassOf ψ) φ m G) ∧
    (∀ {n' : ℕ} (φ : ChainMSOFormula k (n' + 1) 0) (m : ℕ)
      (hDec : decideBoundedPreimageReparam ψ φ m = true),
      IsCoordReparameterization (chainClassOf ψ) φ m (constructMReparam ψ φ m hDec)) ∧
    (∀ {n : ℕ} (φ : ChainMSOFormula k n 0) (m : ℕ),
      decideBoundedPreimageReparam ψ φ m = true →
      let res := computeMinimalReparam ψ φ
      res.1 ≤ m ∧ IsCoordReparameterization (chainClassOf ψ) φ res.1 res.2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n φ m
    cases n with
    | zero =>
      dsimp only [decideBoundedPreimageReparam]
      by_cases hm : m = 0
      · subst hm
        simp only [↓reduceIte, true_iff]
        have hZero : computeMinimalReparam ψ φ =
            ⟨0, φ.and (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 ψ)⟩ :=
          computeMinimalReparamUniv_zero _
        have hSpec := (computeMinimalReparam_spec ψ φ).1.1.toIsBoundedPreimageReparam
        rw [hZero] at hSpec
        exact ⟨_, hSpec⟩
      · simp only [hm, ↓reduceIte, Bool.not_eq_true']
        have hEmptyEval : MSOType.evalFormula (φ.and ψ) (le_refl _) (emptyType k (φ.and ψ).qr 0) =
            false ↔ ¬ (φ.and ψ).Realize (Chain.empty k) Fin.elim0 Fin.elim0 := by
          have hEval := realize_iff_evalFormula (φ.and ψ) (le_refl _)
            (Chain.empty k) Fin.elim0 Fin.elim0
          have hE : chainType (φ.and ψ).qr (Chain.empty k) Fin.elim0 Fin.elim0 =
              emptyType k (φ.and ψ).qr 0 := chainSentType_empty (φ.and ψ).qr
          rw [hE] at hEval
          rw [hEval]
          cases MSOType.evalFormula (φ.and ψ) (le_refl _) (emptyType k (φ.and ψ).qr 0) <;> simp
        rw [hEmptyEval]
        constructor
        · intro hNotEmpty
          refine ⟨ChainMSOFormula.reindex Fin.elim0 Fin.elim0 φ, ⟨?_, ⟨1, fun M _ b => ?_⟩⟩⟩
          · intro M hM a
            have ha : a = Fin.elim0 := by funext i; exact i.elim0
            subst ha
            constructor
            · intro hφ
              have hNe : Nonempty M.carrier := by
                by_contra hE
                have hIsE : IsEmpty M.carrier := not_nonempty_iff.mp hE
                have hTy : chainSentType (φ.and ψ).qr M.toChain =
                    chainSentType (φ.and ψ).qr (Chain.empty k) := by
                  rw [chainSentType_of_isEmpty hIsE, chainSentType_empty]
                have hBoth : (φ.and ψ).Realize M.toChain Fin.elim0 Fin.elim0 :=
                  ChainMSOFormula.realize_and.mpr ⟨hφ, hM⟩
                exact hNotEmpty ((realize_iff_of_chainType_eq hTy (le_refl _)).mp hBoth)
              obtain ⟨x⟩ := hNe
              refine ⟨fun _ => x, ?_⟩
              rw [ChainMSOFormula.realize_reindex]
              have h1 : Fin.append Fin.elim0 (fun _ : Fin m => x) ∘ Fin.elim0 = Fin.elim0 := by
                funext i; exact i.elim0
              have h2 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
                funext i; exact i.elim0
              rw [h1, h2]; exact hφ
            · rintro ⟨b, hb⟩
              rw [ChainMSOFormula.realize_reindex] at hb
              have h1 : Fin.append Fin.elim0 b ∘ Fin.elim0 = Fin.elim0 := by
                funext i; exact i.elim0
              have h2 : (Fin.elim0 : Fin 0 → Set M.carrier) ∘ Fin.elim0 = Fin.elim0 := by
                funext i; exact i.elim0
              rw [h1, h2] at hb; exact hb
          · have hSub : { a : Fin 0 → M.carrier |
                (ChainMSOFormula.reindex Fin.elim0 Fin.elim0 φ).Realize
                  M.toChain (Fin.append a b) Fin.elim0 } ⊆
                ({Fin.elim0} : Set (Fin 0 → M.carrier)) := by
              intro a _; simp only [Set.mem_singleton_iff]; funext i; exact i.elim0
            calc _ ≤ ({Fin.elim0} : Set (Fin 0 → M.carrier)).encard := Set.encard_le_encard hSub
              _ = 1 := Set.encard_singleton _
        · rintro ⟨G, hG⟩ hAndE
          obtain ⟨hφE, hψE⟩ := ChainMSOFormula.realize_and.mp hAndE
          have hMemE : CountableChain.empty k ∈ chainClassOf ψ := hψE
          obtain ⟨b, _⟩ := (hG.same_domain (CountableChain.empty k) hMemE Fin.elim0).mp hφE
          exact (b ⟨0, Nat.pos_of_ne_zero hm⟩).elim
    | succ n' =>
      simp only [decideBoundedPreimageReparam, decide_eq_true_eq]
      obtain ⟨hCoord, hMin, _⟩ := computeMinimalReparam_spec ψ φ
      constructor
      · intro hle
        exact ⟨padCoordReparam hle (computeMinimalReparam ψ φ).2,
          (padCoordReparam_coord hle hCoord).1.toIsBoundedPreimageReparam⟩
      · rintro ⟨G, hG⟩
        exact hMin.2 m G hG
  · intro n' φ m hDec
    exact padCoordReparam_coord (of_decide_eq_true hDec) (computeMinimalReparam_spec ψ φ).1
  · intro n φ m hDec
    cases n with
    | zero =>
      have hSpec := (computeMinimalReparam_spec ψ φ).1
      have hDim : (computeMinimalReparam ψ φ).1 = 0 := by
        rw [computeMinimalReparam, computeMinimalReparamUniv_zero]
      exact ⟨by rw [hDim]; exact Nat.zero_le m, hSpec⟩
    | succ n' =>
      exact ⟨of_decide_eq_true hDec, (computeMinimalReparam_spec ψ φ).1⟩

/-! ### All-Pumpable Disjunct Extraction for Minimal Reparameterizations (for Section 5) -/

/-- If `G(x̄, ȳ)` is a minimal `d`-dimensional functional reparameterization (`d ≥ 1`) of `φ` over
all countable chains, then the image formula `∃ x̄, G(x̄, ȳ)` admits a countable-satisfiable
all-pumpable ordered type disjunct `(π, τ)` at rank `q = max 2 ((projImageFormula G).qr + 2)`. -/
theorem exists_allPumpable_disjunct_of_minimal {k n d' : ℕ}
    {φ : ChainMSOFormula k n 0} {G : ChainMSOFormula k (n + (d' + 1)) 0}
    (hMin : IsMinimalReparameterization Set.univ φ (d' + 1) G) :
    let ψ := projImageFormula G
    let q := max 2 (ψ.qr + 2)
    ∃ (π : Equiv.Perm (Fin (d' + 1))) (τ : Fin (d' + 2) → MSOType k q 0 0),
      τ 0 ∈ countableTypes k q ∧
      (∀ i : Fin (d' + 1), τ i.succ ∈ hasMinCountableTypes k q (le_max_left 2 (ψ.qr + 2))) ∧
      (∀ i : Fin (d' + 1), IsPumpablePair (τ i.castSucc) (τ i.succ)) ∧
      (∀ (M : CountableChain k) (b : Fin (d' + 1) → M.carrier),
        (orderedTypeFormula τ).Realize M.toChain b Fin.elim0 →
        ψ.Realize M.toChain (b ∘ π.symm) Fin.elim0) := by
  intro ψ q
  have hr2 : 2 ≤ q := le_max_left _ _
  have hr1 : 1 ≤ q := le_trans (by decide : 1 ≤ 2) hr2
  by_contra hNot
  have hNoNone : ∀ p ∈ satOrderedDisjuncts ψ, findNonPumpable hr1 p.2 ≠ none := by
    intro ⟨π, τ⟩ hMem hNone
    obtain ⟨hτ0, hτs, hImp⟩ := mem_satOrderedDisjuncts_spec hMem
    exact hNot ⟨π, τ, hτ0, hτs, findNonPumpable_eq_none hr1 τ hNone, hImp⟩
  have hStep := reducedDisjunctList_step ψ hNoNone
  have hDLe : disjMaxDim (reducedDisjunctList ψ) ≤ d' := reducedDisjunctList_dim_le ψ
  have hBack := reparamFromProj_boundedPreimage hMin.1.toIsBoundedPreimageReparam
    hStep.1.toIsBoundedPreimageReparam
  have hGe := hMin.2 (disjMaxDim (reducedDisjunctList ψ)) _ hBack
  omega

end Papers.arxiv_2605_18248

end
