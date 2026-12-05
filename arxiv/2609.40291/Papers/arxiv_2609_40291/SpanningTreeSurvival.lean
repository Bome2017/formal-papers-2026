module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Brandhuber, Graham R. Brown,
   Sebastien MacDonald, Paolo Pichini, Gabriele Travaglini, Pablo Vives Matasan, "The classical
   limit of the Magnus expansion", arXiv:2609.40291 (v1), https://arxiv.org/abs/2609.40291.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2609_40291.SpanningTreeSurvivalBase
public import Papers.arxiv_2609_40291.TreePosets

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2609_40291.SolomonIdempotent

/-!
# Survival of Spanning Trees under the Adjoint Eulerian Projector

This module completes Appendix C (`spanningtreesnotshufflessection`) of `arXiv:2609.40291v1`,
proving under standard Lean axioms that the adjoint first Eulerian projector `π₁*` never
annihilates the sign-weighted word sum `F_g` of a simple oriented spanning tree:

- Inductive word-pairing evaluation `⟨F_{g|_S}, L_{g|_S}⟩ = 2^(|S| - 1)`
  (`wordPairing_signWordSumOn_treeLiePolyOn`) via leaf insertion/deletion on subset-indexed
  bijection words (`consLeftEquiv`, `snocRightEquiv`).
- Full spanning-tree pairing identity `⟨F_g, L_g⟩ = 2^(n - 1)`
  (`wordPairing_signWordSum_treeLiePoly`).
- Adjoint Eulerian pairing identity `⟨π₁*(F_g), L_g⟩ = 2^(n - 1)`
  (`wordPairing_adjointEulerianProj_signWordSum_treeLiePoly`) and non-vanishing
  `adjointEulerianProj_signWordSum_ne_zero` over any field of characteristic zero, together with
  worked checks on `directedChain 0`, `directedChain 1`, and `threeStarOut`.

## Main declarations

- `Papers.«arxiv-2609.40291».wordPairing_signWordSumOn_treeLiePolyOn`,
  `Papers.«arxiv-2609.40291».wordPairing_signWordSum_treeLiePoly`,
  `Papers.«arxiv-2609.40291».wordPairing_adjointEulerianProj_signWordSum_treeLiePoly`,
  `Papers.«arxiv-2609.40291».adjointEulerianProj_signWordSum_ne_zero`.
- `Papers.«arxiv-2609.40291».survival_example_directedChain_zero`,
  `Papers.«arxiv-2609.40291».survival_example_directedChain_one`,
  `Papers.«arxiv-2609.40291».survival_example_threeStarOut`.

## Source correspondence

- `arXiv:2609.40291v1`, Appendix C (`spanningtreesnotshufflessection`,
  `eq:TreeLiePairing`–`eq: non-zeroliecomponent`, `lines 4161–4287`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2609_40291

/-! ### Leaf-insertion bijections and pairing identity `⟨F_T, L_T⟩ = 2^(n - 1)` -/

private lemma wordOfTuple_cast {R A : Type*} [CommRing R] {m k : ℕ} (h : m = k)
    (u : Fin k → A) : wordOfTuple R (u ∘ Fin.cast h) = wordOfTuple R u := by
  subst h
  rfl

private lemma wordOfTuple_one (R : Type*) [CommRing R] {A : Type*} (u : Fin 1 → A) :
    wordOfTuple R u = FreeAlgebra.ι R (u 0) := by
  rw [wordOfTuple_def, List.ofFn_succ, List.ofFn_zero]
  have h1 : FreeMonoid.ofList [u 0] = FreeMonoid.of (u 0) := rfl
  rw [h1, wordBasis_of]

private lemma wordOfTuple_cons (R : Type*) [CommRing R] {A : Type*} {m : ℕ}
    (a : A) (u : Fin m → A) :
    wordOfTuple R (Fin.cons a u) = FreeAlgebra.ι R a * wordOfTuple R u := by
  rw [wordOfTuple_def, wordOfTuple_def, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  have hcons : FreeMonoid.ofList (a :: List.ofFn u) =
      FreeMonoid.of a * FreeMonoid.ofList (List.ofFn u) := rfl
  rw [hcons, wordBasis_mul, wordBasis_of]

private lemma wordOfTuple_snoc (R : Type*) [CommRing R] {A : Type*} {m : ℕ}
    (u : Fin m → A) (a : A) :
    wordOfTuple R (Fin.snoc (α := fun _ ↦ A) u a) = wordOfTuple R u * FreeAlgebra.ι R a := by
  rw [wordOfTuple_def, wordOfTuple_def, List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hsnoc : FreeMonoid.ofList (List.ofFn u ++ [a]) =
      FreeMonoid.ofList (List.ofFn u) * FreeMonoid.of a := rfl
  rw [hsnoc, wordBasis_mul, wordBasis_of]

private noncomputable def bijWordSubmodule (R : Type*) [CommRing R] {n : ℕ}
    (S : Finset (Fin n)) : Submodule R (FreeAlgebra R (Fin n)) :=
  Submodule.span R (Set.range (wordOfBij R (n := n) (S := S)))

private def insertEraseOptionEquiv {n : ℕ} {S : Finset (Fin n)} {ℓ : Fin n} (hℓS : ℓ ∈ S) :
    Option (S.erase ℓ) ≃ S where
  toFun
    | none => ⟨ℓ, hℓS⟩
    | some x => ⟨x.1, Finset.mem_of_mem_erase x.2⟩
  invFun x :=
    if hx : x.1 = ℓ then none
    else some ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
  left_inv x := by
    cases x with
    | none => simp
    | some y =>
      have hne : y.1 ≠ ℓ := (Finset.mem_erase.mp y.2).1
      simp [hne]
  right_inv x := by
    by_cases hx : x.1 = ℓ
    · simp only [hx, ↓reduceDIte]
      exact Subtype.ext hx.symm
    · simp [hx]

private def consLeftEquiv {n : ℕ} {S : Finset (Fin n)} {ℓ : Fin n} (hℓS : ℓ ∈ S)
    (e' : Fin (S.erase ℓ).card ≃ S.erase ℓ) : Fin S.card ≃ S :=
  let hc : (S.erase ℓ).card + 1 = S.card := Finset.card_erase_add_one hℓS
  let e1 : Fin ((S.erase ℓ).card + 1) ≃ S :=
    { toFun := Fin.cases ⟨ℓ, hℓS⟩ fun j ↦ ⟨(e' j).1, Finset.mem_of_mem_erase (e' j).2⟩
      invFun := fun x ↦
        if hx : x.1 = ℓ then 0
        else (e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).succ
      left_inv := fun k ↦ by
        refine Fin.cases ?_ (fun j ↦ ?_) k
        · simp
        · have hne : (e' j).1 ≠ ℓ := (Finset.mem_erase.mp (e' j).2).1
          simp [hne]
      right_inv := fun x ↦ by
        by_cases hx : x.1 = ℓ
        · simp only [hx, ↓reduceDIte, Fin.cases_zero]
          exact Subtype.ext hx.symm
        · simp [hx] }
  (Fin.castOrderIso hc.symm).toEquiv.trans e1

private def snocRightEquiv {n : ℕ} {S : Finset (Fin n)} {ℓ : Fin n} (hℓS : ℓ ∈ S)
    (e' : Fin (S.erase ℓ).card ≃ S.erase ℓ) : Fin S.card ≃ S :=
  let hc : (S.erase ℓ).card + 1 = S.card := Finset.card_erase_add_one hℓS
  let e2 : Fin ((S.erase ℓ).card + 1) ≃ S :=
    { toFun := Fin.lastCases ⟨ℓ, hℓS⟩ fun j ↦ ⟨(e' j).1, Finset.mem_of_mem_erase (e' j).2⟩
      invFun := fun x ↦
        if hx : x.1 = ℓ then Fin.last (S.erase ℓ).card
        else (e'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).castSucc
      left_inv := fun k ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp
        · have hne : (e' j).1 ≠ ℓ := (Finset.mem_erase.mp (e' j).2).1
          simp [hne]
      right_inv := fun x ↦ by
        by_cases hx : x.1 = ℓ
        · simp only [hx, ↓reduceDIte, Fin.lastCases_last]
          exact Subtype.ext hx.symm
        · simp [hx] }
  (Fin.castOrderIso hc.symm).toEquiv.trans e2

private lemma wordOfBij_consLeftEquiv (R : Type*) [CommRing R] {n : ℕ} {S : Finset (Fin n)}
    {ℓ : Fin n} (hℓS : ℓ ∈ S) (e' : Fin (S.erase ℓ).card ≃ S.erase ℓ) :
    wordOfBij R (consLeftEquiv hℓS e') = FreeAlgebra.ι R ℓ * wordOfBij R e' := by
  have hc : (S.erase ℓ).card + 1 = S.card := Finset.card_erase_add_one hℓS
  rw [wordOfBij_def, wordOfBij_def, ← wordOfTuple_cons, ← wordOfTuple_cast hc]
  congr 1
  ext k
  refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [consLeftEquiv]

private lemma wordOfBij_snocRightEquiv (R : Type*) [CommRing R] {n : ℕ} {S : Finset (Fin n)}
    {ℓ : Fin n} (hℓS : ℓ ∈ S) (e' : Fin (S.erase ℓ).card ≃ S.erase ℓ) :
    wordOfBij R (snocRightEquiv hℓS e') = wordOfBij R e' * FreeAlgebra.ι R ℓ := by
  have hc : (S.erase ℓ).card + 1 = S.card := Finset.card_erase_add_one hℓS
  rw [wordOfBij_def, wordOfBij_def, ← wordOfTuple_snoc, ← wordOfTuple_cast hc]
  congr 1
  ext k
  refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [snocRightEquiv]

private lemma freeAlgebra_lie_def {R A : Type*} [CommRing R] (x y : FreeAlgebra R A) :
    ⁅x, y⁆ = x * y - y * x :=
  rfl

private lemma treeLiePolyOn_mem_bijWordSubmodule (R : Type*) [CommRing R] {n : ℕ}
    (g : OrientedMultigraph n) (S : Finset (Fin n)) :
    treeLiePolyOn R g S ∈ bijWordSubmodule R S := by
  obtain ⟨k, hk⟩ : ∃ k, S.card = k := ⟨S.card, rfl⟩
  induction k using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    subst hk
    by_cases h1 : S.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      rw [treeLiePolyOn_singleton]
      let e₀ : Fin ({a} : Finset (Fin n)).card ≃ ({a} : Finset (Fin n)) :=
        { toFun := fun _ ↦ ⟨a, Finset.mem_singleton_self a⟩
          invFun := fun _ ↦ ⟨0, by simp⟩
          left_inv := fun j ↦
            have hc : ({a} : Finset (Fin n)).card = 1 := Finset.card_singleton a
            have hj : (j : ℕ) < 1 := hc ▸ j.isLt
            Fin.ext (by omega)
          right_inv := fun x ↦ Subtype.ext (Finset.mem_singleton.mp x.2).symm }
      have he₀ : wordOfBij R e₀ = FreeAlgebra.ι R a := by
        have hc : ({a} : Finset (Fin n)).card = 1 := Finset.card_singleton a
        have hu : (fun k ↦ (e₀ k).1) = (fun _ : Fin 1 ↦ a) ∘ Fin.cast hc := by ext k; rfl
        rw [wordOfBij_def, hu, wordOfTuple_cast, wordOfTuple_one]
      rw [← he₀, bijWordSubmodule]
      exact Submodule.subset_span ⟨e₀, rfl⟩
    · by_cases hT : (g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree ∧ 2 ≤ S.card
      · rw [treeLiePolyOn_step R g S hT.1 hT.2]
        let ℓ := treeLeaf g S hT.1 hT.2
        have hℓS : ℓ ∈ S := treeLeaf_mem g S hT.1 hT.2
        have hlt : (S.erase ℓ).card < S.card := Finset.card_erase_lt_of_mem hℓS
        have hsub : treeLiePolyOn R g (S.erase ℓ) ∈ bijWordSubmodule R (S.erase ℓ) :=
          ih _ hlt _ rfl
        have hleft_mem : ∀ P ∈ bijWordSubmodule R (S.erase ℓ),
            FreeAlgebra.ι R ℓ * P ∈ bijWordSubmodule R S := by
          intro P hP
          rw [bijWordSubmodule] at hP ⊢
          induction hP using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨e', rfl⟩
            rw [← wordOfBij_consLeftEquiv R hℓS e']
            exact Submodule.subset_span ⟨consLeftEquiv hℓS e', rfl⟩
          | zero => rw [mul_zero]; exact Submodule.zero_mem _
          | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
          | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
        have hright_mem : ∀ P ∈ bijWordSubmodule R (S.erase ℓ),
            P * FreeAlgebra.ι R ℓ ∈ bijWordSubmodule R S := by
          intro P hP
          rw [bijWordSubmodule] at hP ⊢
          induction hP using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨e', rfl⟩
            rw [← wordOfBij_snocRightEquiv R hℓS e']
            exact Submodule.subset_span ⟨snocRightEquiv hℓS e', rfl⟩
          | zero => rw [zero_mul]; exact Submodule.zero_mem _
          | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
          | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
        have hleft := hleft_mem _ hsub
        have hright := hright_mem _ hsub
        split_ifs
        · rw [freeAlgebra_lie_def]
          exact Submodule.sub_mem _ hleft hright
        · rw [freeAlgebra_lie_def]
          exact Submodule.sub_mem _ hright hleft
      · rw [treeLiePolyOn_eq_zero R g S h1 hT]
        exact Submodule.zero_mem _

private lemma signOrderBij_split_leaf (R : Type*) [CommRing R] {n : ℕ}
    (g : OrientedMultigraph n) {S : Finset (Fin n)} {ℓ v : Fin n}
    (hℓS : ℓ ∈ S) (hvT : v ∈ S.erase ℓ)
    (huniq : ∀ w ∈ S.erase ℓ, w ≠ v → g.underlying.mult ℓ w = 0)
    (e : Fin S.card ≃ S) (e' : Fin (S.erase ℓ).card ≃ S.erase ℓ)
    (hrel : ∀ x y : S.erase ℓ,
      (e.symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩ < e.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩) ↔
        e'.symm x < e'.symm y) :
    signOrderBij R g S e =
      (if e.symm ⟨ℓ, hℓS⟩ < e.symm ⟨v, Finset.mem_of_mem_erase hvT⟩ then (1 : R) else -1) ^
          g.dirMult ℓ v *
        (if e.symm ⟨v, Finset.mem_of_mem_erase hvT⟩ < e.symm ⟨ℓ, hℓS⟩ then (1 : R) else -1) ^
          g.dirMult v ℓ *
        signOrderBij R g (S.erase ℓ) e' := by
  let φ := insertEraseOptionEquiv hℓS
  let F (i j : Option (S.erase ℓ)) : R :=
    (if e.symm (φ i) < e.symm (φ j) then (1 : R) else -1) ^ g.dirMult (φ i).1 (φ j).1
  have hprod : signOrderBij R g S e =
      ∏ i : Option (S.erase ℓ), ∏ j : Option (S.erase ℓ), F i j := by
    rw [signOrderBij_def]
    symm
    refine Fintype.prod_equiv φ _ _ fun i ↦ ?_
    exact Fintype.prod_equiv φ _ _ fun j ↦ rfl
  rw [hprod, Fintype.prod_option]
  simp_rw [Fintype.prod_option]
  have h00 : F none none = 1 := by
    simp [F, φ, insertEraseOptionEquiv, g.loopless]
  have hrow : (∏ j : S.erase ℓ, F none (some j)) =
      (if e.symm ⟨ℓ, hℓS⟩ < e.symm ⟨v, Finset.mem_of_mem_erase hvT⟩ then (1 : R) else -1) ^
        g.dirMult ℓ v := by
    refine Finset.prod_eq_single (⟨v, hvT⟩ : S.erase ℓ) ?_ ?_
    · intro w _ hwv
      have hw_ne : w.1 ≠ v := fun h ↦ hwv (Subtype.ext h)
      have hm0 : g.underlying.mult ℓ w.1 = 0 := huniq w.1 w.2 hw_ne
      have hd0 : g.dirMult ℓ w.1 = 0 := by
        rw [OrientedMultigraph.underlying_mult] at hm0; omega
      simp [F, φ, insertEraseOptionEquiv, hd0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcol : (∏ i : S.erase ℓ, F (some i) none) =
      (if e.symm ⟨v, Finset.mem_of_mem_erase hvT⟩ < e.symm ⟨ℓ, hℓS⟩ then (1 : R) else -1) ^
        g.dirMult v ℓ := by
    refine Finset.prod_eq_single (⟨v, hvT⟩ : S.erase ℓ) ?_ ?_
    · intro w _ hwv
      have hw_ne : w.1 ≠ v := fun h ↦ hwv (Subtype.ext h)
      have hm0 : g.underlying.mult ℓ w.1 = 0 := huniq w.1 w.2 hw_ne
      have hd0 : g.dirMult w.1 ℓ = 0 := by
        rw [OrientedMultigraph.underlying_mult] at hm0; omega
      simp [F, φ, insertEraseOptionEquiv, hd0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsub : (∏ i : S.erase ℓ, ∏ j : S.erase ℓ, F (some i) (some j)) =
      signOrderBij R g (S.erase ℓ) e' := by
    rw [signOrderBij_def]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have hφ_some : ∀ x : S.erase ℓ, φ (some x) = ⟨x.1, Finset.mem_of_mem_erase x.2⟩ :=
      fun _ ↦ rfl
    dsimp only [F]
    rw [hφ_some i, hφ_some j]
    simp only [hrel i j]
  rw [Finset.prod_mul_distrib, h00, one_mul, hrow, hcol, hsub]
  ring

private lemma signOrderBij_consLeftEquiv (R : Type*) [CommRing R] {n : ℕ}
    (g : OrientedMultigraph n) {S : Finset (Fin n)} {ℓ v : Fin n}
    (hℓS : ℓ ∈ S) (hvT : v ∈ S.erase ℓ)
    (huniq : ∀ w ∈ S.erase ℓ, w ≠ v → g.underlying.mult ℓ w = 0)
    (e' : Fin (S.erase ℓ).card ≃ S.erase ℓ) :
    signOrderBij R g S (consLeftEquiv hℓS e') =
      (-1 : R) ^ g.dirMult v ℓ * signOrderBij R g (S.erase ℓ) e' := by
  have hc : (S.erase ℓ).card + 1 = S.card := Finset.card_erase_add_one hℓS
  have hsymm_l : (consLeftEquiv hℓS e').symm ⟨ℓ, hℓS⟩ = Fin.cast hc 0 := by
    simp [consLeftEquiv]
  have hsymm_s : ∀ x : S.erase ℓ,
      (consLeftEquiv hℓS e').symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩ =
        Fin.cast hc (e'.symm x).succ := fun x ↦ by
    have hne : x.1 ≠ ℓ := (Finset.mem_erase.mp x.2).1
    simp [consLeftEquiv, hne]
  have hrel : ∀ x y : S.erase ℓ,
      ((consLeftEquiv hℓS e').symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩ <
        (consLeftEquiv hℓS e').symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩) ↔
        e'.symm x < e'.symm y := fun x y ↦ by
    rw [hsymm_s x, hsymm_s y]
    simp only [Fin.lt_def, Fin.val_cast]
    exact Fin.succ_lt_succ_iff
  rw [signOrderBij_split_leaf R g hℓS hvT huniq (consLeftEquiv hℓS e') e' hrel,
    hsymm_l, hsymm_s ⟨v, hvT⟩]
  simp only [Fin.lt_def, Fin.val_cast]
  have hlt1 : ((0 : Fin ((S.erase ℓ).card + 1)) : ℕ) < ((e'.symm ⟨v, hvT⟩).succ : ℕ) := by
    simp
  have hlt2 : ¬ ((e'.symm ⟨v, hvT⟩).succ : ℕ) < ((0 : Fin ((S.erase ℓ).card + 1)) : ℕ) := by
    simp
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hlt2, one_pow, one_mul]

private lemma signOrderBij_snocRightEquiv (R : Type*) [CommRing R] {n : ℕ}
    (g : OrientedMultigraph n) {S : Finset (Fin n)} {ℓ v : Fin n}
    (hℓS : ℓ ∈ S) (hvT : v ∈ S.erase ℓ)
    (huniq : ∀ w ∈ S.erase ℓ, w ≠ v → g.underlying.mult ℓ w = 0)
    (e' : Fin (S.erase ℓ).card ≃ S.erase ℓ) :
    signOrderBij R g S (snocRightEquiv hℓS e') =
      (-1 : R) ^ g.dirMult ℓ v * signOrderBij R g (S.erase ℓ) e' := by
  have hc : (S.erase ℓ).card + 1 = S.card := Finset.card_erase_add_one hℓS
  have hsymm_l : (snocRightEquiv hℓS e').symm ⟨ℓ, hℓS⟩ = Fin.cast hc (Fin.last _) := by
    simp [snocRightEquiv]
  have hsymm_s : ∀ x : S.erase ℓ,
      (snocRightEquiv hℓS e').symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩ =
        Fin.cast hc (e'.symm x).castSucc := fun x ↦ by
    have hne : x.1 ≠ ℓ := (Finset.mem_erase.mp x.2).1
    simp [snocRightEquiv, hne]
  have hrel : ∀ x y : S.erase ℓ,
      ((snocRightEquiv hℓS e').symm ⟨x.1, Finset.mem_of_mem_erase x.2⟩ <
        (snocRightEquiv hℓS e').symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩) ↔
        e'.symm x < e'.symm y := fun x y ↦ by
    rw [hsymm_s x, hsymm_s y]
    simp only [Fin.lt_def, Fin.val_cast]
    exact Fin.castSucc_lt_castSucc_iff
  rw [signOrderBij_split_leaf R g hℓS hvT huniq (snocRightEquiv hℓS e') e' hrel,
    hsymm_l, hsymm_s ⟨v, hvT⟩]
  simp only [Fin.lt_def, Fin.val_cast]
  have hlt1 : ((e'.symm ⟨v, hvT⟩).castSucc : ℕ) < (Fin.last (S.erase ℓ).card : ℕ) :=
    Fin.castSucc_lt_last _
  have hlt2 : ¬ (Fin.last (S.erase ℓ).card : ℕ) < ((e'.symm ⟨v, hvT⟩).castSucc : ℕ) :=
    not_lt.mpr (Fin.le_last _)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt2,
    ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h, one_pow, mul_one]

private lemma wordPairing_signWordSumOn_mul_leaf (R : Type*) [CommRing R] {n : ℕ}
    (g : OrientedMultigraph n) {S : Finset (Fin n)} {ℓ v : Fin n}
    (hℓS : ℓ ∈ S) (hvT : v ∈ S.erase ℓ)
    (huniq : ∀ w ∈ S.erase ℓ, w ≠ v → g.underlying.mult ℓ w = 0)
    {P : FreeAlgebra R (Fin n)} (hP : P ∈ bijWordSubmodule R (S.erase ℓ)) :
    wordPairing (signWordSumOn R g S) (FreeAlgebra.ι R ℓ * P) =
        (-1 : R) ^ g.dirMult v ℓ * wordPairing (signWordSumOn R g (S.erase ℓ)) P ∧
      wordPairing (signWordSumOn R g S) (P * FreeAlgebra.ι R ℓ) =
        (-1 : R) ^ g.dirMult ℓ v * wordPairing (signWordSumOn R g (S.erase ℓ)) P := by
  classical
  rw [bijWordSubmodule] at hP
  induction hP using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨e', rfl⟩
    have hL : wordPairing (signWordSumOn R g S) (FreeAlgebra.ι R ℓ * wordOfBij R e') =
        signOrderBij R g S (consLeftEquiv hℓS e') := by
      rw [← wordOfBij_consLeftEquiv R hℓS e', signWordSumOn_def, map_sum, LinearMap.sum_apply]
      rw [Finset.sum_eq_single (consLeftEquiv hℓS e')]
      · simp
      · intro e _ hne
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hR : wordPairing (signWordSumOn R g S) (wordOfBij R e' * FreeAlgebra.ι R ℓ) =
        signOrderBij R g S (snocRightEquiv hℓS e') := by
      rw [← wordOfBij_snocRightEquiv R hℓS e', signWordSumOn_def, map_sum, LinearMap.sum_apply]
      rw [Finset.sum_eq_single (snocRightEquiv hℓS e')]
      · simp
      · intro e _ hne
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hT : wordPairing (signWordSumOn R g (S.erase ℓ)) (wordOfBij R e') =
        signOrderBij R g (S.erase ℓ) e' := by
      rw [signWordSumOn_def, map_sum, LinearMap.sum_apply, Finset.sum_eq_single e']
      · simp
      · intro e _ hne
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hL, hR, hT, signOrderBij_consLeftEquiv R g hℓS hvT huniq e',
      signOrderBij_snocRightEquiv R g hℓS hvT huniq e']
    exact ⟨rfl, rfl⟩
  | zero => exact ⟨by simp, by simp⟩
  | add x y _ _ hx hy =>
    exact ⟨by simp only [mul_add, map_add, hx.1, hy.1],
      by simp only [add_mul, map_add, hx.2, hy.2, mul_add]⟩
  | smul c x _ hx =>
    simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, hx.1, hx.2]
    exact ⟨by ring, by ring⟩

/-- **Inductive Spanning-Tree Pairing Identity** on any vertex subset `S`: for a simple induced
oriented tree on `S`, `⟨F_{g|_S}, L_{g|_S}⟩ = 2^(|S| - 1)` (`eq:TreeLiePairing`). -/
theorem wordPairing_signWordSumOn_treeLiePolyOn (R : Type*) [CommRing R] {n : ℕ}
    (g : OrientedMultigraph n) (S : Finset (Fin n))
    (hT : (g.underlying.toSimpleGraph.induce (S : Set (Fin n))).IsTree)
    (hSimple : ∀ i ∈ S, ∀ j ∈ S, g.underlying.mult i j ≤ 1) :
    wordPairing (signWordSumOn R g S) (treeLiePolyOn R g S) = (2 : R) ^ (S.card - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, S.card = k := ⟨S.card, rfl⟩
  induction k using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    subst hk
    have hne : S.Nonempty := by
      obtain ⟨x, hx⟩ := hT.connected.nonempty
      exact ⟨x, hx⟩
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr hne
    rcases eq_or_lt_of_le hpos with h1 | h2
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1.symm
      rw [signWordSumOn_singleton, treeLiePolyOn_singleton, Finset.card_singleton, Nat.sub_self,
        pow_zero, ← wordBasis_of R a, wordPairing_wordBasis_left, wordCoeff_wordBasis,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · let ℓ := treeLeaf g S hT h2
      let v := treeLeafNeighbor g S hT h2
      have hℓS : ℓ ∈ S := treeLeaf_mem g S hT h2
      have hvT : v ∈ S.erase ℓ := treeLeafNeighbor_mem g S hT h2
      have hvS : v ∈ S := Finset.mem_of_mem_erase hvT
      have hadj : g.underlying.toSimpleGraph.Adj ℓ v := treeLeafNeighbor_adj g S hT h2
      have huniq : ∀ w ∈ S.erase ℓ, w ≠ v → g.underlying.mult ℓ w = 0 := fun w hw hwv ↦ by
        by_contra h0
        have hadj_w : g.underlying.toSimpleGraph.Adj ℓ w :=
          (UndirectedMultigraph.toSimpleGraph_adj _ _ _).mpr (Nat.pos_of_ne_zero h0)
        exact hwv (treeLeafNeighbor_unique g S hT h2 hw hadj_w)
      have hT' := isTree_erase_treeLeaf g S hT h2
      have hSimple' : ∀ i ∈ S.erase ℓ, ∀ j ∈ S.erase ℓ, g.underlying.mult i j ≤ 1 :=
        fun i hi j hj ↦ hSimple i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
      have hlt : (S.erase ℓ).card < S.card := Finset.card_erase_lt_of_mem hℓS
      have hcard_eq : (S.erase ℓ).card + 1 = S.card := Finset.card_erase_add_one hℓS
      have hT'_pos : 1 ≤ (S.erase ℓ).card := Finset.card_pos.mpr ⟨v, hvT⟩
      have hIH : wordPairing (signWordSumOn R g (S.erase ℓ)) (treeLiePolyOn R g (S.erase ℓ)) =
          (2 : R) ^ ((S.erase ℓ).card - 1) := ih _ hlt (S.erase ℓ) hT' hSimple' rfl
      have hsub := treeLiePolyOn_mem_bijWordSubmodule R g (S.erase ℓ)
      obtain ⟨hL, hR⟩ := wordPairing_signWordSumOn_mul_leaf R g hℓS hvT huniq hsub
      have hmult1 : g.dirMult ℓ v + g.dirMult v ℓ = 1 := by
        have hpos_m : 0 < g.underlying.mult ℓ v :=
          (UndirectedMultigraph.toSimpleGraph_adj _ _ _).mp hadj
        have hle_m : g.underlying.mult ℓ v ≤ 1 := hSimple ℓ hℓS v hvS
        rw [← OrientedMultigraph.underlying_mult]
        omega
      have hexp : S.card - 1 = ((S.erase ℓ).card - 1) + 1 := by omega
      rw [treeLiePolyOn_step R g S hT h2, hexp, pow_succ']
      split_ifs with hdir
      · have hdir' : 0 < g.dirMult ℓ v := hdir
        have hdir1 : g.dirMult ℓ v = 1 := by omega
        have hdir0 : g.dirMult v ℓ = 0 := by omega
        rw [freeAlgebra_lie_def, map_sub, hL, hR, hIH, hdir0, hdir1, pow_zero, pow_one]
        ring
      · have hdir' : ¬ 0 < g.dirMult ℓ v := hdir
        have hdir0 : g.dirMult ℓ v = 0 := by omega
        have hdir1 : g.dirMult v ℓ = 1 := by omega
        rw [freeAlgebra_lie_def, map_sub, hR, hL, hIH, hdir0, hdir1, pow_zero, pow_one]
        ring

/-- **Spanning-Tree Lie Pairing Identity** (`eq:TreeLiePairing`): for any simple oriented spanning
tree `g` on `n` vertices, `⟨F_g, L_g⟩ = 2^(n - 1)`. -/
theorem wordPairing_signWordSum_treeLiePoly (R : Type*) [CommRing R] {n : ℕ}
    (g : OrientedMultigraph n) (hT : g.underlying.toSimpleGraph.IsTree)
    (hSimple : ∀ i j, g.underlying.mult i j ≤ 1) :
    wordPairing (signWordSum R g) (treeLiePoly R g) = (2 : R) ^ (n - 1) := by
  let φ : g.underlying.toSimpleGraph.induce
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ≃g
      g.underlying.toSimpleGraph :=
    { toFun := Subtype.val
      invFun := fun i ↦ ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hTun : (g.underlying.toSimpleGraph.induce
      ((Finset.univ : Finset (Fin n)) : Set (Fin n))).IsTree := φ.isTree_iff.mpr hT
  rw [← signWordSumOn_univ, treeLiePoly_def,
    wordPairing_signWordSumOn_treeLiePolyOn R g Finset.univ hTun fun i _ j _ ↦ hSimple i j,
    Finset.card_fin]

/-- Pairing identity after applying the adjoint Eulerian projector (`eq:TreeLiePairing` +
`π₁(L_g) = L_g`): `⟨π₁*(F_g), L_g⟩ = 2^(n - 1)` over any field of characteristic zero. -/
theorem wordPairing_adjointEulerianProj_signWordSum_treeLiePoly (R : Type*) [Field R]
    [CharZero R] {n : ℕ} (g : OrientedMultigraph n) (hT : g.underlying.toSimpleGraph.IsTree)
    (hSimple : ∀ i j, g.underlying.mult i j ≤ 1) :
    wordPairing (adjointEulerianProj (signWordSum R g)) (treeLiePoly R g) = (2 : R) ^ (n - 1) := by
  rw [wordPairing_symm, wordPairing_adjointEulerianProj,
    eulerianProj_of_mem_lieSpan (treeLiePoly_mem_lieSpan R g),
    wordPairing_symm, wordPairing_signWordSum_treeLiePoly R g hT hSimple]

/-- **Survival of Spanning Trees under the Adjoint Eulerian Projector** (Appendix C, `L4283`):
over any field of characteristic zero, the adjoint Eulerian projector `π₁*` does not annihilate
the sign-weighted word sum `F_g` of any simple oriented spanning tree `g`. -/
theorem adjointEulerianProj_signWordSum_ne_zero (R : Type*) [Field R] [CharZero R] {n : ℕ}
    (g : OrientedMultigraph n) (hT : g.underlying.toSimpleGraph.IsTree)
    (hSimple : ∀ i j, g.underlying.mult i j ≤ 1) :
    adjointEulerianProj (signWordSum R g) ≠ 0 := by
  intro h0
  have hpair := wordPairing_adjointEulerianProj_signWordSum_treeLiePoly R g hT hSimple
  rw [h0, map_zero, LinearMap.zero_apply] at hpair
  exact pow_ne_zero (n - 1) (two_ne_zero (α := R)) hpair.symm

/-! ### Non-degenerate worked examples: `directedChain 0`, `directedChain 1`, `threeStarOut` -/

/-- Non-degenerate 1-vertex example (`directedChain 0`): `F_g = ι 0`, `⟨F_g, L_g⟩ = 1`, and
`π₁*(F_g) ≠ 0`. -/
theorem survival_example_directedChain_zero (R : Type*) [Field R] [CharZero R] :
    (directedChain 0).underlying.toSimpleGraph.IsTree ∧
      signWordSum R (directedChain 0) = FreeAlgebra.ι R 0 ∧
      wordPairing (signWordSum R (directedChain 0)) (treeLiePoly R (directedChain 0)) = 1 ∧
      adjointEulerianProj (signWordSum R (directedChain 0)) ≠ 0 := by
  have : Subsingleton (Fin (0 + 1)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  have hT : (directedChain 0).underlying.toSimpleGraph.IsTree := SimpleGraph.IsTree.of_subsingleton
  have hSimple : ∀ i j : Fin 1, (directedChain 0).underlying.mult i j ≤ 1 := fun i j ↦ by
    fin_cases i; fin_cases j; simp
  refine ⟨hT, signWordSum_one R (directedChain 0), ?_, ?_⟩
  · simpa using wordPairing_signWordSum_treeLiePoly R (directedChain 0) hT hSimple
  · exact adjointEulerianProj_signWordSum_ne_zero R (directedChain 0) hT hSimple

/-- Non-degenerate 2-vertex example (`directedChain 1`, `0 → 1`): `⟨F_g, L_g⟩ = 2` and
`π₁*(F_g) ≠ 0`. -/
theorem survival_example_directedChain_one (R : Type*) [Field R] [CharZero R] :
    (directedChain 1).underlying.toSimpleGraph.IsTree ∧
      wordPairing (signWordSum R (directedChain 1)) (treeLiePoly R (directedChain 1)) = 2 ∧
      adjointEulerianProj (signWordSum R (directedChain 1)) ≠ 0 := by
  have hadj : (directedChain 1).underlying.toSimpleGraph.Adj 0 1 := by
    simp [UndirectedMultigraph.toSimpleGraph_adj, OrientedMultigraph.underlying_mult]
  have hconn : (directedChain 1).underlying.toSimpleGraph.Connected :=
    ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;> first
      | exact SimpleGraph.Reachable.refl _
      | exact hadj.reachable
      | exact hadj.symm.reachable⟩
  have hacyc : (directedChain 1).underlying.toSimpleGraph.IsAcyclic :=
    SimpleGraph.IsAcyclic.of_card_le_two (by simp)
  have hT : (directedChain 1).underlying.toSimpleGraph.IsTree := ⟨hconn, hacyc⟩
  have hSimple : ∀ i j : Fin 2, (directedChain 1).underlying.mult i j ≤ 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [OrientedMultigraph.underlying_mult]
  refine ⟨hT, ?_, adjointEulerianProj_signWordSum_ne_zero R (directedChain 1) hT hSimple⟩
  simpa using wordPairing_signWordSum_treeLiePoly R (directedChain 1) hT hSimple

/-- Non-degenerate 3-vertex outgoing star example (`threeStarOut`): `⟨F_g, L_g⟩ = 4` and
`π₁*(F_g) ≠ 0`. -/
theorem survival_example_threeStarOut (R : Type*) [Field R] [CharZero R] :
    threeStarOut.underlying.toSimpleGraph.IsTree ∧
      wordPairing (signWordSum R threeStarOut) (treeLiePoly R threeStarOut) = 4 ∧
      adjointEulerianProj (signWordSum R threeStarOut) ≠ 0 := by
  classical
  let G := threeStarOut.underlying.toSimpleGraph
  have h01 : G.Adj 0 1 := by
    simp [G, UndirectedMultigraph.toSimpleGraph_adj, OrientedMultigraph.underlying_mult]
  have h02 : G.Adj 0 2 := by
    simp [G, UndirectedMultigraph.toSimpleGraph_adj, OrientedMultigraph.underlying_mult]
  have hconn : G.Connected :=
    ⟨fun u v ↦ by
      have hu : G.Reachable 0 u := by
        fin_cases u
        · exact SimpleGraph.Reachable.refl _
        · exact h01.reachable
        · exact h02.reachable
      have hv : G.Reachable 0 v := by
        fin_cases v
        · exact SimpleGraph.Reachable.refl _
        · exact h01.reachable
        · exact h02.reachable
      exact hu.symm.trans hv⟩
  have hedge : G.edgeFinset = {s(0, 1), s(0, 2)} := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      fin_cases i <;> fin_cases j <;>
        simp [G, UndirectedMultigraph.toSimpleGraph_adj, OrientedMultigraph.underlying_mult]
  have hcard : Nat.card G.edgeSet + 1 = Nat.card (Fin 3) := by
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hedge,
      Finset.card_pair (by decide), Nat.card_eq_fintype_card, Fintype.card_fin]
  have hT : G.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩
  have hSimple : ∀ i j : Fin 3, threeStarOut.underlying.mult i j ≤ 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [OrientedMultigraph.underlying_mult]
  refine ⟨hT, ?_, adjointEulerianProj_signWordSum_ne_zero R threeStarOut hT hSimple⟩
  norm_num [wordPairing_signWordSum_treeLiePoly R threeStarOut hT hSimple]

end Papers.arxiv_2609_40291
