module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Kumar, Abhiruk Lahiri, C. Seshadhri,
   "Reducing the Randomness in Partition Oracles for Bounded Degree Minor-Free Graphs",
   arXiv:2605.23509, https://arxiv.org/abs/2605.23509. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23509.RamseyCore
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Nth

/-!
# Comparison-Based Ramsey Theorems (`thm:ramsey2`, `thm:finite-ramsey`)

This module proves the finite and infinite comparison-based Ramsey theorems of Section 2.1 of
Kumar, Lahiri, and Seshadhri (`arXiv:2605.23509`), building on
`Papers.«arxiv-2605.23509».RamseyCore`:

- `Papers.«arxiv-2605.23509».theorem_finite_ramsey_comparison`: finite Ramsey theorem
  (`thm:finite-ramsey`, sharp repair: comparison-based on all ordered `k_i`-tuples from `C` and
  constant on all strictly increasing `k_i`-tuples / unordered `k_i`-subsets of `C`).
- `Papers.arxiv_2605_23509.finite_ramsey_constant_ordered_counterexample`: counterexample
  showing why literal constancy on all ordered `k`-tuples fails.
- `Papers.«arxiv-2605.23509».infinite_hypergraph_ramsey`: infinite hypergraph Ramsey theorem.
- `Papers.«arxiv-2605.23509».theorem_infinite_ramsey_comparison`: infinite comparison-based
  Ramsey theorem (`thm:ramsey2`).
-/

namespace Papers.arxiv_2605_23509

open Finset

public section

/-- Given two tuples `x, y : Fin k → ℕ` with the same order type, their images `e_x, e_y` have
the same cardinality `m ≤ k`, and a single index map `σ : Fin k → Fin m` recovers both `x` and `y`
via `orderEmbOfFin`. -/
private theorem sameOrderType_decomp {k : ℕ} (x y : Fin k → ℕ) (hord : SameOrderType x y) :
    ∃ (m : ℕ) (hx : (univ.image x).card = m) (hy : (univ.image y).card = m)
      (σ : Fin k → Fin m),
      m ≤ k ∧
      (∀ i, x i = (univ.image x).orderEmbOfFin hx (σ i)) ∧
      (∀ i, y i = (univ.image y).orderEmbOfFin hy (σ i)) := by
  let ex := (univ : Finset (Fin k)).image x
  let ey := (univ : Finset (Fin k)).image y
  have hxy_lt : ∀ i j : Fin k, x i < x j ↔ y i < y j := fun i j => by
    constructor <;> intro h
    · exact not_le.mp fun hle => not_le_of_gt h ((hord j i).mpr hle)
    · exact not_le.mp fun hle => not_le_of_gt h ((hord j i).mp hle)
  have hxy_eq : ∀ i j : Fin k, x i = x j ↔ y i = y j := fun i j => by
    constructor <;> intro h
    · exact le_antisymm ((hord i j).mp (le_of_eq h)) ((hord j i).mp (le_of_eq h.symm))
    · exact le_antisymm ((hord i j).mpr (le_of_eq h)) ((hord j i).mpr (le_of_eq h.symm))
  have hcard : ex.card = ey.card := by
    let f : {v // v ∈ ex} → {v // v ∈ ey} := fun ⟨v, hv⟩ =>
      let i := (mem_image.mp hv).choose
      ⟨y i, mem_image.mpr ⟨i, mem_univ i, rfl⟩⟩
    have hf_bij : Function.Bijective f := by
      constructor
      · rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
        have h1 : x (mem_image.mp hv₁).choose = v₁ := (mem_image.mp hv₁).choose_spec.2
        have h2 : x (mem_image.mp hv₂).choose = v₂ := (mem_image.mp hv₂).choose_spec.2
        have hy_eq : y (mem_image.mp hv₁).choose = y (mem_image.mp hv₂).choose :=
          congrArg Subtype.val heq
        apply Subtype.ext
        dsimp only
        rw [← h1, ← h2]
        exact (hxy_eq _ _).mpr hy_eq
      · rintro ⟨w, hw⟩
        rcases mem_image.mp hw with ⟨j, _, rfl⟩
        have hxj : x j ∈ ex := mem_image.mpr ⟨j, mem_univ j, rfl⟩
        refine ⟨⟨x j, hxj⟩, Subtype.ext ?_⟩
        dsimp only
        have h1 : x (mem_image.mp hxj).choose = x j := (mem_image.mp hxj).choose_spec.2
        exact (hxy_eq _ _).mp h1
    have := Fintype.card_of_bijective hf_bij
    simpa [Fintype.card_coe] using this
  let m := ex.card
  have hm_le : m ≤ k := by
    calc m = (univ.image x).card := rfl
      _ ≤ (univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  have hx : ex.card = m := rfl
  have hy : ey.card = m := hcard.symm
  have hmem_x : ∀ i, ∃ idx : Fin m, ex.orderEmbOfFin hx idx = x i := fun i => by
    have : x i ∈ Set.range (ex.orderEmbOfFin hx) := by
      rw [Finset.range_orderEmbOfFin]; exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
    exact this
  let σ : Fin k → Fin m := fun i => (hmem_x i).choose
  have hσx : ∀ i, ex.orderEmbOfFin hx (σ i) = x i := fun i => (hmem_x i).choose_spec
  have hidx_rep : ∀ r : Fin m, ∃ i : Fin k, σ i = r := fun r => by
    have hmem : ex.orderEmbOfFin hx r ∈ ex := Finset.orderEmbOfFin_mem ex hx r
    rcases mem_image.mp hmem with ⟨i, _, hi⟩
    refine ⟨i, (ex.orderEmbOfFin hx).injective ?_⟩
    rw [hσx i, hi]
  let g : Fin m → ℕ := fun r => y (hidx_rep r).choose
  have hg_mem : ∀ r : Fin m, g r ∈ ey := fun r => mem_image.mpr ⟨_, mem_univ _, rfl⟩
  have hg_mono : StrictMono g := by
    intro r₁ r₂ hr
    have h1 : x (hidx_rep r₁).choose = ex.orderEmbOfFin hx r₁ := by
      rw [← hσx, (hidx_rep r₁).choose_spec]
    have h2 : x (hidx_rep r₂).choose = ex.orderEmbOfFin hx r₂ := by
      rw [← hσx, (hidx_rep r₂).choose_spec]
    have hlt : x (hidx_rep r₁).choose < x (hidx_rep r₂).choose := by
      rw [h1, h2]; exact (ex.orderEmbOfFin hx).strictMono hr
    exact (hxy_lt _ _).mp hlt
  have hg_eq : g = ey.orderEmbOfFin hy := Finset.orderEmbOfFin_unique hy hg_mem hg_mono
  refine ⟨m, hx, hy, σ, hm_le, fun i => (hσx i).symm, fun i => ?_⟩
  rw [← hg_eq]
  dsimp only [g]
  have hxi : x i = x (hidx_rep (σ i)).choose := by
    rw [← hσx i, ← hσx (hidx_rep (σ i)).choose, (hidx_rep (σ i)).choose_spec]
  exact (hxy_eq _ _).mp hxi

/-- Single-function finite Ramsey lemma for comparison-basedness. -/
private theorem exists_finite_ramsey_single (k w n : ℕ) :
    ∃ N : ℕ, ∀ f : (Fin k → ℕ) → Fin w,
      ∃ C : Finset (Fin N), C.card = n ∧
        IsComparisonBasedOn (↑(C.image Fin.val) : Set ℕ) f := by
  suffices h : ∀ m₀ : ℕ, m₀ ≤ k →
      ∃ N : ℕ, ∀ f : (Fin k → ℕ) → Fin w,
        ∃ C : Finset (Fin N), C.card = n ∧
          ∀ (m : ℕ), 1 ≤ m → m ≤ m₀ →
            ∀ (e₁ e₂ : Finset (Fin N)) (h₁ : e₁.card = m) (h₂ : e₂.card = m),
              e₁ ⊆ C → e₂ ⊆ C → ∀ σ : Fin k → Fin m,
                f (fun i => (e₁.orderEmbOfFin h₁ (σ i)).1) =
                f (fun i => (e₂.orderEmbOfFin h₂ (σ i)).1) by
    obtain ⟨N, hN⟩ := h k (le_refl k)
    refine ⟨N, fun f => ?_⟩
    obtain ⟨C, hCcard, hC⟩ := hN f
    refine ⟨C, hCcard, fun x y hx hy hord => ?_⟩
    by_cases hk0 : k = 0
    · subst hk0
      congr 1; funext i; exact Fin.elim0 i
    · obtain ⟨m, hxm, hym, σ, hmle, hxeq, hyeq⟩ := sameOrderType_decomp x y hord
      have hm1 : 1 ≤ m := by
        have hne : (univ.image x).Nonempty :=
          Finset.Nonempty.image ⟨⟨0, Nat.pos_of_ne_zero hk0⟩, mem_univ _⟩ x
        have := Finset.card_pos.mpr hne
        omega
      let exN : Finset (Fin N) := C.filter (fun v => v.1 ∈ univ.image x)
      let eyN : Finset (Fin N) := C.filter (fun v => v.1 ∈ univ.image y)
      have hexN_img : exN.image Fin.val = univ.image x := by
        ext a
        simp only [exN, mem_image, mem_filter]
        constructor
        · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
        · rintro ⟨i, _, rfl⟩
          have hxi : x i ∈ C.image Fin.val := by simpa using hx i
          rcases mem_image.mp hxi with ⟨v, hvC, hveq⟩
          exact ⟨v, ⟨hvC, hveq ▸ ⟨i, mem_univ i, rfl⟩⟩, hveq⟩
      have heyN_img : eyN.image Fin.val = univ.image y := by
        ext a
        simp only [eyN, mem_image, mem_filter]
        constructor
        · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
        · rintro ⟨i, _, rfl⟩
          have hyi : y i ∈ C.image Fin.val := by simpa using hy i
          rcases mem_image.mp hyi with ⟨v, hvC, hveq⟩
          exact ⟨v, ⟨hvC, hveq ▸ ⟨i, mem_univ i, rfl⟩⟩, hveq⟩
      have hexN_card : exN.card = m := by
        have := Finset.card_image_of_injective exN Fin.val_injective
        rw [hexN_img, hxm] at this
        exact this.symm
      have heyN_card : eyN.card = m := by
        have := Finset.card_image_of_injective eyN Fin.val_injective
        rw [heyN_img, hym] at this
        exact this.symm
      have hfx : (fun i => (exN.orderEmbOfFin hexN_card (σ i)).1) = x := by
        have huniq : (fun r => (exN.orderEmbOfFin hexN_card r).1) =
            (univ.image x).orderEmbOfFin hxm := by
          apply Finset.orderEmbOfFin_unique hxm
          · intro r
            rw [← hexN_img]
            exact mem_image.mpr ⟨_, Finset.orderEmbOfFin_mem exN hexN_card r, rfl⟩
          · intro r₁ r₂ hr
            exact Fin.lt_def.mp ((exN.orderEmbOfFin hexN_card).strictMono hr)
        funext i
        have := congrFun huniq (σ i)
        rw [this, ← hxeq i]
      have hfy : (fun i => (eyN.orderEmbOfFin heyN_card (σ i)).1) = y := by
        have huniq : (fun r => (eyN.orderEmbOfFin heyN_card r).1) =
            (univ.image y).orderEmbOfFin hym := by
          apply Finset.orderEmbOfFin_unique hym
          · intro r
            rw [← heyN_img]
            exact mem_image.mpr ⟨_, Finset.orderEmbOfFin_mem eyN heyN_card r, rfl⟩
          · intro r₁ r₂ hr
            exact Fin.lt_def.mp ((eyN.orderEmbOfFin heyN_card).strictMono hr)
        funext i
        have := congrFun huniq (σ i)
        rw [this, ← hyeq i]
      rw [← hfx, ← hfy]
      exact hC m hm1 hmle exN eyN hexN_card heyN_card (filter_subset _ _) (filter_subset _ _) σ
  intro m₀
  induction m₀ with
  | zero =>
      intro _
      refine ⟨n, fun _ => ⟨univ, by simp, fun m hm1 hm0 => by omega⟩⟩
  | succ m₀ ih =>
      intro hm₀
      obtain ⟨M, hM⟩ := ih (by omega)
      let W := Fintype.card ((Fin k → Fin (m₀ + 1)) → Fin w)
      let N := hypergraphRamsey (m₀ + 1) M W
      refine ⟨N, fun f => ?_⟩
      by_cases hw0 : w = 0
      · subst hw0
        exact Fin.elim0 (f (fun _ => 0))
      · let equivW : ((Fin k → Fin (m₀ + 1)) → Fin w) ≃ Fin W := Fintype.equivFin _
        let χ : Finset (Fin N) → Fin W := fun e =>
          if he : e.card = m₀ + 1 then
            equivW (fun σ => f (fun i => (e.orderEmbOfFin he (σ i)).1))
          else
            equivW (fun _ => ⟨0, Nat.pos_of_ne_zero hw0⟩)
        obtain ⟨Y, hYcard, hYmono⟩ := hypergraphRamsey_spec (m₀ + 1) M W χ
        let emb := Y.orderEmbOfFin hYcard
        let f' : (Fin k → ℕ) → Fin w := fun x =>
          f (fun i => if h : x i < M then (emb ⟨x i, h⟩).1 else x i)
        obtain ⟨Z, hZcard, hZ⟩ := hM f'
        let C : Finset (Fin N) := Z.map emb.toEmbedding
        have hCsubY : C ⊆ Y := by
          intro v hv
          rcases mem_map.mp hv with ⟨z, _, rfl⟩
          exact Finset.orderEmbOfFin_mem Y hYcard z
        refine ⟨C, by simp [C, hZcard], fun m hm1 hmle e₁ e₂ h₁ h₂ he₁ he₂ σ => ?_⟩
        by_cases hmeq : m = m₀ + 1
        · subst hmeq
          have heqχ := hYmono e₁ e₂ (he₁.trans hCsubY) (he₂.trans hCsubY) h₁ h₂
          simp only [χ, h₁, h₂, ↓reduceDIte] at heqχ
          exact congrFun (equivW.injective heqχ) σ
        · have hmle' : m ≤ m₀ := by omega
          let e₁' := Z.filter (fun z => emb z ∈ e₁)
          let e₂' := Z.filter (fun z => emb z ∈ e₂)
          have hmap₁ : e₁'.map emb.toEmbedding = e₁ := by
            ext v
            simp only [e₁', mem_map, mem_filter]
            constructor
            · rintro ⟨z, ⟨_, hz⟩, rfl⟩; exact hz
            · intro hv
              rcases mem_map.mp (he₁ hv) with ⟨z, hzZ, rfl⟩
              exact ⟨z, ⟨hzZ, hv⟩, rfl⟩
          have hmap₂ : e₂'.map emb.toEmbedding = e₂ := by
            ext v
            simp only [e₂', mem_map, mem_filter]
            constructor
            · rintro ⟨z, ⟨_, hz⟩, rfl⟩; exact hz
            · intro hv
              rcases mem_map.mp (he₂ hv) with ⟨z, hzZ, rfl⟩
              exact ⟨z, ⟨hzZ, hv⟩, rfl⟩
          have hc₁' : e₁'.card = m := by
            have := congrArg Finset.card hmap₁; simpa [h₁] using this
          have hc₂' : e₂'.card = m := by
            have := congrArg Finset.card hmap₂; simpa [h₂] using this
          have hcomp₁ : (fun r => emb (e₁'.orderEmbOfFin hc₁' r)) = e₁.orderEmbOfFin h₁ := by
            apply Finset.orderEmbOfFin_unique h₁
            · intro r
              rw [← hmap₁]
              exact mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem e₁' hc₁' r, rfl⟩
            · exact emb.strictMono.comp (e₁'.orderEmbOfFin hc₁').strictMono
          have hcomp₂ : (fun r => emb (e₂'.orderEmbOfFin hc₂' r)) = e₂.orderEmbOfFin h₂ := by
            apply Finset.orderEmbOfFin_unique h₂
            · intro r
              rw [← hmap₂]
              exact mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem e₂' hc₂' r, rfl⟩
            · exact emb.strictMono.comp (e₂'.orderEmbOfFin hc₂').strictMono
          have hstep := hZ m hm1 hmle' e₁' e₂' hc₁' hc₂' (filter_subset _ _) (filter_subset _ _) σ
          simp only [f'] at hstep
          have h1eq : (fun i =>
              if h : (e₁'.orderEmbOfFin hc₁' (σ i)).1 < M then
                (emb ⟨(e₁'.orderEmbOfFin hc₁' (σ i)).1, h⟩).1
              else (e₁'.orderEmbOfFin hc₁' (σ i)).1) =
              fun i => (e₁.orderEmbOfFin h₁ (σ i)).1 := by
            funext i
            have hlt := (e₁'.orderEmbOfFin hc₁' (σ i)).2
            simp only [hlt, ↓reduceDIte, Fin.eta]
            exact congrArg Fin.val (congrFun hcomp₁ (σ i))
          have h2eq : (fun i =>
              if h : (e₂'.orderEmbOfFin hc₂' (σ i)).1 < M then
                (emb ⟨(e₂'.orderEmbOfFin hc₂' (σ i)).1, h⟩).1
              else (e₂'.orderEmbOfFin hc₂' (σ i)).1) =
              fun i => (e₂.orderEmbOfFin h₂ (σ i)).1 := by
            funext i
            have hlt := (e₂'.orderEmbOfFin hc₂' (σ i)).2
            simp only [hlt, ↓reduceDIte, Fin.eta]
            exact congrArg Fin.val (congrFun hcomp₂ (σ i))
          rw [h1eq, h2eq] at hstep
          exact hstep

/-- Finite Ramsey theorem for comparison-based functions (`thm:finite-ramsey`, sharp repair):
for any finite number `α` of arities `k : Fin α → ℕ`, palette size `w`, and target size `n`,
there exists a finite `N` (depending only on `α, k, w, n`) such that for every family of functions
`f : ∀ i : Fin α, (Fin (k i) → ℕ) → Fin w`, there exists `C ⊆ Fin N` of size `n` on which
every `f i` is comparison-based (and in particular constant on all strictly increasing `k i`-tuples
/ unordered `k i`-subsets of `C`). -/
theorem theorem_finite_ramsey_comparison (α : ℕ) (k : Fin α → ℕ) (w n : ℕ) :
    ∃ N : ℕ, ∀ f : (i : Fin α) → (Fin (k i) → ℕ) → Fin w,
      ∃ C : Finset (Fin N), C.card = n ∧
        (∀ i : Fin α, IsComparisonBasedOn (↑(C.image Fin.val) : Set ℕ) (f i)) ∧
        (∀ i : Fin α, ∀ x y : Fin (k i) → ℕ,
          StrictMono x → StrictMono y →
          (∀ j, x j ∈ C.image Fin.val) → (∀ j, y j ∈ C.image Fin.val) →
          f i x = f i y) := by
  induction α generalizing n with
  | zero =>
      refine ⟨n, fun _ => ⟨univ, by simp, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
  | succ α ih =>
      obtain ⟨M, hM⟩ := ih (fun i => k i.castSucc) n
      obtain ⟨N, hN⟩ := exists_finite_ramsey_single (k (Fin.last α)) w M
      refine ⟨N, fun f => ?_⟩
      obtain ⟨Y, hYcard, hYcomp⟩ := hN (f (Fin.last α))
      let emb := Y.orderEmbOfFin hYcard
      let f' : (i : Fin α) → (Fin (k i.castSucc) → ℕ) → Fin w :=
        fun i x => f i.castSucc (fun j => if h : x j < M then (emb ⟨x j, h⟩).1 else x j)
      obtain ⟨Z, hZcard, hZcomp, _⟩ := hM f'
      let C : Finset (Fin N) := Z.map emb.toEmbedding
      have hCsubY : (↑(C.image Fin.val) : Set ℕ) ⊆ ↑(Y.image Fin.val) := by
        intro a ha
        simp only [Finset.mem_coe, mem_image] at ha ⊢
        rcases ha with ⟨v, hvC, rfl⟩
        rcases mem_map.mp hvC with ⟨z, _, rfl⟩
        exact ⟨emb z, Finset.orderEmbOfFin_mem Y hYcard z, rfl⟩
      have hcomp_all : ∀ i : Fin (α + 1),
          IsComparisonBasedOn (↑(C.image Fin.val) : Set ℕ) (f i) := by
        intro i
        refine Fin.lastCases ?_ (fun i₀ => ?_) i
        · exact hYcomp.mono hCsubY
        · intro x y hx hy hord
          have hlift : ∀ u : Fin (k i₀.castSucc) → ℕ,
              (∀ j, u j ∈ (↑(C.image Fin.val) : Set ℕ)) →
              ∃ u' : Fin (k i₀.castSucc) → Fin M,
                (∀ j, u' j ∈ Z) ∧ (∀ j, (emb (u' j)).1 = u j) := by
            intro u hu
            have hex : ∀ j, ∃ z ∈ Z, (emb z).1 = u j := fun j => by
              have hj : u j ∈ C.image Fin.val := by simpa using hu j
              rcases mem_image.mp hj with ⟨v, hvC, hv⟩
              rcases mem_map.mp hvC with ⟨z, hzZ, rfl⟩
              exact ⟨z, hzZ, hv⟩
            exact ⟨fun j => (hex j).choose, fun j => (hex j).choose_spec.1,
              fun j => (hex j).choose_spec.2⟩
          obtain ⟨x', hx'Z, hx'eq⟩ := hlift x hx
          obtain ⟨y', hy'Z, hy'eq⟩ := hlift y hy
          have hord' : SameOrderType (fun j => (x' j).1) (fun j => (y' j).1) := by
            intro a b
            have h1 : (x' a).1 ≤ (x' b).1 ↔ x a ≤ x b := by
              rw [← hx'eq a, ← hx'eq b]
              change x' a ≤ x' b ↔ emb (x' a) ≤ emb (x' b)
              exact emb.le_iff_le.symm
            have h2 : (y' a).1 ≤ (y' b).1 ↔ y a ≤ y b := by
              rw [← hy'eq a, ← hy'eq b]
              change y' a ≤ y' b ↔ emb (y' a) ≤ emb (y' b)
              exact emb.le_iff_le.symm
            rw [h1, h2]
            exact hord a b
          have hcomp := hZcomp i₀ (fun j => (x' j).1) (fun j => (y' j).1)
            (fun j => by simpa using mem_image.mpr ⟨x' j, hx'Z j, rfl⟩)
            (fun j => by simpa using mem_image.mpr ⟨y' j, hy'Z j, rfl⟩) hord'
          simp only [f'] at hcomp
          have hx_fn : (fun j =>
              if h : (x' j).1 < M then (emb ⟨(x' j).1, h⟩).1 else (x' j).1) = x := by
            funext j; simp only [(x' j).2, ↓reduceDIte, Fin.eta, hx'eq j]
          have hy_fn : (fun j =>
              if h : (y' j).1 < M then (emb ⟨(y' j).1, h⟩).1 else (y' j).1) = y := by
            funext j; simp only [(y' j).2, ↓reduceDIte, Fin.eta, hy'eq j]
          rw [hx_fn, hy_fn] at hcomp
          exact hcomp
      refine ⟨C, by simp [C, hZcard], hcomp_all, fun i x y hmx hmy hx hy => ?_⟩
      apply hcomp_all i x y (fun j => by simpa using hx j) (fun j => by simpa using hy j)
      intro a b
      rw [hmx.le_iff_le, hmy.le_iff_le]

/-- Counterexample to the literal ordered-constancy wording in `thm:finite-ramsey`
(`main.tex` L794): for `f (x, y) = [x < y]`, no subset `C ⊆ Fin N` of size `≥ 2` makes `f`
constant on all ordered `2`-tuples from `C`. -/
theorem finite_ramsey_constant_ordered_counterexample :
    let f : (Fin 2 → ℕ) → Fin 2 := fun x => if x 0 < x 1 then 1 else 0
    ∀ (N : ℕ) (C : Finset (Fin N)), 2 ≤ C.card →
      ¬ (∀ x y : Fin 2 → ℕ,
          (∀ i, x i ∈ C.image Fin.val) → (∀ i, y i ∈ C.image Fin.val) → f x = f y) := by
  intro f N C hC2 hconst
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have hval : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
  let x : Fin 2 → ℕ := fun i => if i.1 = 0 then a.1 else b.1
  let y : Fin 2 → ℕ := fun i => if i.1 = 0 then b.1 else a.1
  have hx : ∀ i : Fin 2, x i ∈ C.image Fin.val := fun i => by
    by_cases hi : i.1 = 0
    · simp only [x, hi, ↓reduceIte]; exact mem_image.mpr ⟨a, ha, rfl⟩
    · simp only [x, hi, ↓reduceIte]; exact mem_image.mpr ⟨b, hb, rfl⟩
  have hy : ∀ i : Fin 2, y i ∈ C.image Fin.val := fun i => by
    by_cases hi : i.1 = 0
    · simp only [y, hi, ↓reduceIte]; exact mem_image.mpr ⟨b, hb, rfl⟩
    · simp only [y, hi, ↓reduceIte]; exact mem_image.mpr ⟨a, ha, rfl⟩
  have heq := hconst x y hx hy
  simp only [f, x, y, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at heq
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hnot : ¬ b.1 < a.1 := not_lt_of_gt hlt
    simp [hlt, hnot] at heq
  · have hnot : ¬ a.1 < b.1 := not_lt_of_gt hgt
    simp [hgt, hnot] at heq

/-! ### Infinite Hypergraph Ramsey and `thm:ramsey2` -/

/-- Infinite hypergraph Ramsey theorem: for every `t, w` and every `w`-coloring of `t`-subsets of
`ℕ`, there is an infinite monochromatic set `M ⊆ ℕ`. -/
theorem infinite_hypergraph_ramsey (t w : ℕ) (χ : Finset ℕ → Fin w) :
    ∃ M : Set ℕ, M.Infinite ∧
      ∀ e₁ e₂ : Finset ℕ, (↑e₁ : Set ℕ) ⊆ M → (↑e₂ : Set ℕ) ⊆ M →
        e₁.card = t → e₂.card = t → χ e₁ = χ e₂ := by
  by_cases hw0 : w = 0
  · subst hw0; exact Fin.elim0 (χ ∅)
  induction t generalizing χ with
  | zero =>
      refine ⟨Set.univ, Set.infinite_univ, fun e₁ e₂ _ _ h₁ h₂ => ?_⟩
      rw [Finset.card_eq_zero.mp h₁, Finset.card_eq_zero.mp h₂]
  | succ t ih =>
      have hstep : ∀ S : Set ℕ, S.Infinite →
          ∃ (x : ℕ) (c : Fin w) (S' : Set ℕ),
            x ∈ S ∧ S' ⊆ S ∧ S'.Infinite ∧ (∀ y ∈ S', x < y) ∧
            (∀ e : Finset ℕ, (↑e : Set ℕ) ⊆ S' → e.card = t → χ (insert x e) = c) := by
        intro S hS
        let x := Nat.nth (· ∈ S) 0
        have hxS : x ∈ S := Nat.nth_mem_of_infinite hS 0
        let T := {y ∈ S | x < y}
        have hTinf : T.Infinite := by
          refine Set.infinite_of_forall_exists_gt fun m => ?_
          obtain ⟨y, hyS, hym⟩ := hS.exists_gt (max m x)
          exact ⟨y, ⟨hyS, lt_of_le_of_lt (le_max_right m x) hym⟩,
            lt_of_le_of_lt (le_max_left m x) hym⟩
        let g := Nat.nth (· ∈ T)
        have hg_mono : StrictMono g := Nat.nth_strictMono hTinf
        have hg_mem : ∀ n, g n ∈ T := fun n => Nat.nth_mem_of_infinite hTinf n
        let χ' : Finset ℕ → Fin w := fun e => χ (insert x (e.image g))
        obtain ⟨K, hKinf, hKmono⟩ := ih χ'
        let S' := g '' K
        have hS'inf : S'.Infinite := hKinf.image hg_mono.injective.injOn
        have hS'sub : S' ⊆ S := by
          rintro _ ⟨n, _, rfl⟩; exact (hg_mem n).1
        have hS'gt : ∀ y ∈ S', x < y := by
          rintro _ ⟨n, _, rfl⟩; exact (hg_mem n).2
        let encK := Nat.nth (· ∈ K)
        have hencK_inj : Function.Injective encK := (Nat.nth_strictMono hKinf).injective
        let e0 : Finset ℕ := (Finset.range t).image encK
        have he0_sub : (↑e0 : Set ℕ) ⊆ K := by
          intro a ha
          simp only [e0, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range] at ha
          rcases ha with ⟨i, _, rfl⟩
          exact Nat.nth_mem_of_infinite hKinf i
        have he0_card : e0.card = t := by
          dsimp only [e0]
          rw [Finset.card_image_of_injective _ hencK_inj, Finset.card_range]
        refine ⟨x, χ' e0, S', hxS, hS'sub, hS'inf, hS'gt, fun e heS' hecard => ?_⟩
        have hexK : ∀ a ∈ e, ∃ n ∈ K, g n = a := fun a ha => heS' ha
        classical
        let eK : Finset ℕ := e.attach.image (fun a => (hexK a.1 a.2).choose)
        have heK_img : eK.image g = e := by
          ext a
          simp only [eK, mem_image, mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
            rw [(hexK b hb).choose_spec.2]; exact hb
          · intro ha
            exact ⟨(hexK a ha).choose, ⟨a, ha, rfl⟩, (hexK a ha).choose_spec.2⟩
        have heK_sub : (↑eK : Set ℕ) ⊆ K := by
          intro n hn
          simp only [eK, Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_attach, true_and,
            Subtype.exists] at hn
          rcases hn with ⟨a, ha, rfl⟩
          exact (hexK a ha).choose_spec.1
        have heK_card : eK.card = t := by
          have := Finset.card_image_of_injective eK hg_mono.injective
          rw [heK_img, hecard] at this
          exact this.symm
        rw [← heK_img]
        exact hKmono eK e0 heK_sub he0_sub heK_card he0_card
      let State := {S : Set ℕ // S.Infinite}
      let next : State → State := fun S =>
        let h := hstep S.1 S.2
        ⟨h.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.2.2.1⟩
      let Sseq : ℕ → State := Nat.rec ⟨Set.univ, Set.infinite_univ⟩ (fun _ st => next st)
      let xseq : ℕ → ℕ := fun n => (hstep (Sseq n).1 (Sseq n).2).choose
      let cseq : ℕ → Fin w := fun n => (hstep (Sseq n).1 (Sseq n).2).choose_spec.choose
      have hx_mem : ∀ n, xseq n ∈ (Sseq n).1 := fun n =>
        (hstep (Sseq n).1 (Sseq n).2).choose_spec.choose_spec.choose_spec.1
      have hS_sub : ∀ n, (Sseq (n + 1)).1 ⊆ (Sseq n).1 := fun n =>
        (hstep (Sseq n).1 (Sseq n).2).choose_spec.choose_spec.choose_spec.2.1
      have hS_gt : ∀ n, ∀ y ∈ (Sseq (n + 1)).1, xseq n < y := fun n =>
        (hstep (Sseq n).1 (Sseq n).2).choose_spec.choose_spec.choose_spec.2.2.2.1
      have hS_col : ∀ n, ∀ e : Finset ℕ, (↑e : Set ℕ) ⊆ (Sseq (n + 1)).1 → e.card = t →
          χ (insert (xseq n) e) = cseq n := fun n =>
        (hstep (Sseq n).1 (Sseq n).2).choose_spec.choose_spec.choose_spec.2.2.2.2
      have hS_anti : ∀ {a b : ℕ}, a ≤ b → (Sseq b).1 ⊆ (Sseq a).1 := by
        intro a b hab
        induction b with
        | zero =>
            have : a = 0 := by omega
            subst this; exact subset_rfl
        | succ b ih =>
            rcases eq_or_lt_of_le hab with rfl | hlt
            · exact subset_rfl
            · exact (hS_sub b).trans (ih (by omega))
      have hx_mono : StrictMono xseq := strictMono_nat_of_lt_succ fun n =>
        hS_gt n (xseq (n + 1)) (hx_mem (n + 1))
      obtain ⟨cstar, hcstar⟩ := Finite.exists_infinite_fiber cseq
      let I : Set ℕ := cseq ⁻¹' {cstar}
      have hIinf : I.Infinite := Set.infinite_coe_iff.mp hcstar
      refine ⟨xseq '' I, hIinf.image hx_mono.injective.injOn, ?_⟩
      have hval : ∀ e : Finset ℕ, (↑e : Set ℕ) ⊆ xseq '' I → e.card = t + 1 → χ e = cstar := by
        intro e he hecard
        have hne : e.Nonempty := Finset.card_pos.mp (by omega)
        let a := e.min' hne
        have hae : a ∈ e := Finset.min'_mem e hne
        rcases he hae with ⟨n, hnI, hna⟩
        have hc : cseq n = cstar := hnI
        let rest := e.erase a
        have hrest_card : rest.card = t := by
          rw [Finset.card_erase_of_mem hae, hecard]; omega
        have hrest_sub : (↑rest : Set ℕ) ⊆ (Sseq (n + 1)).1 := by
          intro y hy
          have hye : y ∈ e := mem_of_mem_erase hy
          have hne_a : y ≠ a := (mem_erase.mp hy).1
          have hgt : xseq n < y := by
            rw [hna]
            exact lt_of_le_of_ne (Finset.min'_le e y hye) hne_a.symm
          rcases he hye with ⟨m, _, rfl⟩
          have hnm : n < m := hx_mono.lt_iff_lt.mp hgt
          exact hS_anti (by omega : n + 1 ≤ m) (hx_mem m)
        have heq : e = insert (xseq n) rest := by
          rw [hna, Finset.insert_erase hae]
        rw [heq, hS_col n rest hrest_sub hrest_card, hc]
      exact fun e₁ e₂ he₁ he₂ hc₁ hc₂ => (hval e₁ he₁ hc₁).trans (hval e₂ he₂ hc₂).symm

/-- Infinite Ramsey theorem for comparison-based functions (`thm:ramsey2`): given any finite
collection of functions `f_i : (Fin (k i) → ℕ) → Fin w`, there exists an infinite subset
`M ⊆ ℕ` on which every `f_i` is comparison-based. -/
theorem theorem_infinite_ramsey_comparison (α : ℕ) (k : Fin α → ℕ) (w : ℕ)
    (f : (i : Fin α) → (Fin (k i) → ℕ) → Fin w) :
    ∃ M : Set ℕ, M.Infinite ∧ ∀ i : Fin α, IsComparisonBasedOn M (f i) := by
  by_cases hw0 : w = 0
  · subst hw0
    rcases eq_or_ne α 0 with rfl | hα
    · exact ⟨Set.univ, Set.infinite_univ, fun i => Fin.elim0 i⟩
    · exact Fin.elim0 (f ⟨0, Nat.pos_of_ne_zero hα⟩ (fun _ => 0))
  have hsingle : ∀ (S : Set ℕ), S.Infinite → ∀ (m : ℕ) (g : (Fin m → ℕ) → Fin w),
      ∃ T : Set ℕ, T ⊆ S ∧ T.Infinite ∧ IsComparisonBasedOn T g := by
    intro S hS m g
    suffices h : ∀ r : ℕ, r ≤ m →
        ∃ T : Set ℕ, T ⊆ S ∧ T.Infinite ∧
          ∀ t : ℕ, 1 ≤ t → t ≤ r →
            ∀ (e₁ e₂ : Finset ℕ) (h₁ : e₁.card = t) (h₂ : e₂.card = t),
              (↑e₁ : Set ℕ) ⊆ T → (↑e₂ : Set ℕ) ⊆ T → ∀ σ : Fin m → Fin t,
                g (fun j => e₁.orderEmbOfFin h₁ (σ j)) =
                g (fun j => e₂.orderEmbOfFin h₂ (σ j)) by
      obtain ⟨T, hTS, hTinf, hT⟩ := h m (le_refl m)
      refine ⟨T, hTS, hTinf, fun x y hx hy hord => ?_⟩
      by_cases hm0 : m = 0
      · subst hm0; congr 1; funext j; exact Fin.elim0 j
      · obtain ⟨t, hxt, hyt, σ, htle, hxeq, hyeq⟩ := sameOrderType_decomp x y hord
        have ht1 : 1 ≤ t := by
          have hne : (univ.image x).Nonempty :=
            Finset.Nonempty.image ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, mem_univ _⟩ x
          have := Finset.card_pos.mpr hne
          omega
        have hxsub : (↑(univ.image x) : Set ℕ) ⊆ T := by
          intro a ha
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_univ, true_and] at ha
          rcases ha with ⟨j, rfl⟩; exact hx j
        have hysub : (↑(univ.image y) : Set ℕ) ⊆ T := by
          intro a ha
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_univ, true_and] at ha
          rcases ha with ⟨j, rfl⟩; exact hy j
        have hfx : x = fun j => (univ.image x).orderEmbOfFin hxt (σ j) := funext hxeq
        have hfy : y = fun j => (univ.image y).orderEmbOfFin hyt (σ j) := funext hyeq
        rw [hfx, hfy]
        exact hT t ht1 htle _ _ hxt hyt hxsub hysub σ
    intro r
    induction r with
    | zero =>
        intro _
        exact ⟨S, subset_rfl, hS, fun t ht1 ht0 => by omega⟩
    | succ r ih =>
        intro hr
        obtain ⟨U, hUS, hUinf, hU⟩ := ih (by omega)
        let enc := Nat.nth (· ∈ U)
        have henc_mono : StrictMono enc := Nat.nth_strictMono hUinf
        have henc_mem : ∀ n, enc n ∈ U := fun n => Nat.nth_mem_of_infinite hUinf n
        let W := Fintype.card ((Fin m → Fin (r + 1)) → Fin w)
        let equivW : ((Fin m → Fin (r + 1)) → Fin w) ≃ Fin W := Fintype.equivFin _
        let χ : Finset ℕ → Fin W := fun e =>
          if he : e.card = r + 1 then
            equivW (fun σ => g (fun j => enc (e.orderEmbOfFin he (σ j))))
          else
            equivW (fun _ => ⟨0, Nat.pos_of_ne_zero hw0⟩)
        obtain ⟨K, hKinf, hKmono⟩ := infinite_hypergraph_ramsey (r + 1) W χ
        let T := enc '' K
        have hTU : T ⊆ U := by rintro _ ⟨n, _, rfl⟩; exact henc_mem n
        have hTinf : T.Infinite := hKinf.image henc_mono.injective.injOn
        refine ⟨T, hTU.trans hUS, hTinf, fun t ht1 htle e₁ e₂ h₁ h₂ he₁ he₂ σ => ?_⟩
        by_cases htq : t = r + 1
        · subst htq
          classical
          have hpull : ∀ (e : Finset ℕ) (he : e.card = r + 1), (↑e : Set ℕ) ⊆ T →
              ∃ (eK : Finset ℕ) (heK : eK.card = r + 1), (↑eK : Set ℕ) ⊆ K ∧
                (fun idx => enc (eK.orderEmbOfFin heK idx)) = e.orderEmbOfFin he := by
            intro e he heT
            have hex : ∀ a ∈ e, ∃ n ∈ K, enc n = a := fun a ha => heT ha
            let eK := e.attach.image (fun a => (hex a.1 a.2).choose)
            have himg : eK.image enc = e := by
              ext a
              simp only [eK, mem_image, mem_attach, true_and, Subtype.exists]
              constructor
              · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; rw [(hex b hb).choose_spec.2]; exact hb
              · intro ha; exact ⟨(hex a ha).choose, ⟨a, ha, rfl⟩, (hex a ha).choose_spec.2⟩
            have heKcard : eK.card = r + 1 := by
              have := Finset.card_image_of_injective eK henc_mono.injective
              rw [himg, he] at this; exact this.symm
            have heKsub : (↑eK : Set ℕ) ⊆ K := by
              intro n hn
              simp only [eK, Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_attach, true_and,
                Subtype.exists] at hn
              rcases hn with ⟨a, ha, rfl⟩; exact (hex a ha).choose_spec.1
            refine ⟨eK, heKcard, heKsub, ?_⟩
            apply Finset.orderEmbOfFin_unique he
            · intro idx
              rw [← himg]
              exact mem_image.mpr ⟨_, Finset.orderEmbOfFin_mem eK heKcard idx, rfl⟩
            · exact henc_mono.comp (eK.orderEmbOfFin heKcard).strictMono
          obtain ⟨e₁K, h₁K, h₁Ksub, h₁eq⟩ := hpull e₁ h₁ he₁
          obtain ⟨e₂K, h₂K, h₂Ksub, h₂eq⟩ := hpull e₂ h₂ he₂
          have hχeq := hKmono e₁K e₂K h₁Ksub h₂Ksub h₁K h₂K
          simp only [χ, h₁K, h₂K, ↓reduceDIte] at hχeq
          have hfeq := congrFun (equivW.injective hχeq) σ
          rw [← h₁eq, ← h₂eq]
          exact hfeq
        · exact hU t ht1 (by omega) e₁ e₂ h₁ h₂ (he₁.trans hTU) (he₂.trans hTU) σ
  induction α with
  | zero => exact ⟨Set.univ, Set.infinite_univ, fun i => Fin.elim0 i⟩
  | succ α ih =>
      obtain ⟨S, hSinf, hS⟩ := ih (fun i => k i.castSucc) (fun i => f i.castSucc)
      obtain ⟨T, hTS, hTinf, hTlast⟩ := hsingle S hSinf (k (Fin.last α)) (f (Fin.last α))
      refine ⟨T, hTinf, fun i => ?_⟩
      refine Fin.lastCases hTlast (fun i₀ => (hS i₀).mono hTS) i

end

end Papers.arxiv_2605_23509
