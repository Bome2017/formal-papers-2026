module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34273.OddCycles

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.4 (Part 1): Independent Blowups

This module formalizes the first part of Subsection 6.4 (`subsec:multipartite-cp`) of Huanyi Zhou,
*Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds* (`arXiv:2610.34273`):
Definition 6.8 (`def:independent-blowup`: `indepBlowup`, `completeMultipartiteGraph`) and
Proposition 6.9 (`prop:independent-blowup`: `prop_independent_blowup`).
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib Matrix

/-- Canonical bijection `(Σ i : Fin k, Fin (s i)) ≃ Fin (∑ i : Fin k, s i)` indexing the vertices of
an independent blowup. -/
@[expose] noncomputable def blowupEquiv {k : ℕ} (s : Fin k → ℕ) :
    (Σ i : Fin k, Fin (s i)) ≃ Fin (∑ i : Fin k, s i) :=
  (Fintype.equivFin (Σ i : Fin k, Fin (s i))).trans (finCongr (by simp))

/-- Part projection `Fin (∑ i : Fin k, s i) → Fin k` sending each blowup vertex to its part index.
-/
@[expose] noncomputable def blowupPart {k : ℕ} (s : Fin k →
  ℕ) (v : Fin (∑ i : Fin k, s i)) : Fin k :=
  ((blowupEquiv s).symm v).1

@[simp] theorem blowupPart_blowupEquiv {k : ℕ} (s : Fin k → ℕ) (i : Fin k) (a : Fin (s i)) :
    blowupPart s (blowupEquiv s ⟨i, a⟩) = i := by
  simp [blowupPart]

/-- **Definition 6.8 (`def:independent-blowup`)**: the *independent blowup* `H[s_1, ..., s_k]` on
`Fin (∑ i : Fin k, s i)`, joining `u` and `v` iff `(blowupPart s u, blowupPart s v)` is an edge of
`H`. -/
@[expose] def indepBlowup {k : ℕ} (H : _root_.SimpleGraph (Fin k)) (s : Fin k → ℕ) :
    _root_.SimpleGraph (Fin (∑ i : Fin k, s i)) where
  Adj u v := H.Adj (blowupPart s u) (blowupPart s v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ H.loopless.irrefl _ h⟩

@[simp] theorem indepBlowup_adj {k : ℕ} (H : _root_.SimpleGraph (Fin k)) (s : Fin k → ℕ)
    (u v : Fin (∑ i : Fin k, s i)) :
    (indepBlowup H s).Adj u v ↔ H.Adj (blowupPart s u) (blowupPart s v) := Iff.rfl

/-- **Definition 6.8 (`def:independent-blowup`)**: the *complete multipartite graph*
`K_{s_1, ..., s_k} = K_k[s_1, ..., s_k]`. -/
@[expose] def completeMultipartiteGraph {k : ℕ} (s : Fin k → ℕ) :
    _root_.SimpleGraph (Fin (∑ i : Fin k, s i)) :=
  indepBlowup (⊤ : _root_.SimpleGraph (Fin k)) s

@[simp] theorem completeMultipartiteGraph_adj {k : ℕ} (s : Fin k → ℕ)
    (u v : Fin (∑ i : Fin k, s i)) :
    (completeMultipartiteGraph s).Adj u v ↔ blowupPart s u ≠ blowupPart s v := Iff.rfl

/-- Edge-weight matrix `W_{i, j} = s_i s_j` (`(i, j) ∈ E(H)`) of an independent blowup. -/
@[expose] noncomputable def blowupWeightMatrix {k : ℕ} (H : _root_.SimpleGraph (Fin k)) (s : Fin k →
  ℕ) :
    Matrix (Fin k) (Fin k) ℝ := by
  classical
  exact Matrix.of fun i j ↦ if H.Adj i j then (s i : ℝ) * (s j : ℝ) else 0

theorem isWeightMatrix_blowupWeightMatrix {k : ℕ} (H : _root_.SimpleGraph (Fin k))
    (s : Fin k → ℕ) : IsWeightMatrix (blowupWeightMatrix H s) where
  symm := by
    classical ext i j
    simp only [Matrix.transpose_apply, blowupWeightMatrix, Matrix.of_apply]
    by_cases h : H.Adj j i
    · rw [ifPos h, ifPos h.symm, mul_comm]
    · rw [ifNeg h, ifNeg (mt H.adj_symm h)]
  diag_zero i := by classical simp [blowupWeightMatrix]
  nonneg i j := by
    classical
    dsimp [blowupWeightMatrix]
    split_ifs
    · positivity
    · exact le_rfl

/-- Leg-embedding of a `k`-leg tensor array into `N` legs along `emb : Fin k ↪ Fin N`, padding
unused legs with dimension `1`. -/
private noncomputable def embedLegsArray {F : Type*} {k N : ℕ}
    (emb : Fin k ↪ Fin N) (A : TensorArray k F) : TensorArray N F := by
  classical
  exact
    { dims := fun v ↦ if h : ∃ i : Fin k, emb i = v then A.dims h.choose else 1
      dims_pos := fun v ↦ by
        split_ifs with h
        · exact A.dims_pos h.choose
        · exact Nat.one_pos
      entry := fun idx ↦ A.entry fun i ↦
        have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
        have heq : hex.choose = i := emb.injective hex.choose_spec
        Fin.cast (by rw [difPos hex, heq]) (idx (emb i)) }

private theorem embedLegsArray_restrictsTo {F : Type*} [Field F] {k N : ℕ}
    (emb : Fin k ↪ Fin N) {A B : TensorArray k F} (h : A.RestrictsTo B) :
    (embedLegsArray emb A).RestrictsTo (embedLegsArray emb B) := by
  classical
  obtain ⟨L, hL⟩ := h
  let L_emb : ∀ v : Fin N,
      Matrix (Fin ((embedLegsArray emb A).dims v)) (Fin ((embedLegsArray emb B).dims v)) F :=
    fun v ↦
      if hv : ∃ i : Fin k, emb i = v then
        Matrix.of fun a b ↦
          L hv.choose (Fin.cast (by dsimp [embedLegsArray]; rw [difPos hv]) a)
            (Fin.cast (by dsimp [embedLegsArray]; rw [difPos hv]) b)
      else Matrix.of fun _ _ ↦ 1
  rcases A with ⟨ad, ap, ae⟩
  change TensorArray.mk ad ap (B.applyLocal ap L).entry = TensorArray.mk ad ap ae at hL
  injection hL with _ he
  refine ⟨L_emb, applyLocal_eq_of_entry L_emb fun idx ↦ ?_⟩
  let idx_k : ∀ i : Fin k, Fin (ad i) := fun i ↦
    have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
    Fin.cast (by dsimp [embedLegsArray]; rw [difPos hex, emb.injective hex.choose_spec])
      (idx (emb i))
  change (∑ i : ∀ v : Fin N, Fin ((embedLegsArray emb B).dims v),
      (embedLegsArray emb B).entry i * ∏ v : Fin N, L_emb v (idx v) (i v)) = ae idx_k
  have hj := congrFun he idx_k
  rw [PaperLib.TensorArray.applyLocal_entry] at hj
  rw [← hj]
  let iEquiv : (∀ v : Fin N, Fin ((embedLegsArray emb B).dims v)) ≃ (∀ i : Fin k, Fin (B.dims i)) :=
    { toFun := fun y i ↦
        have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
        Fin.cast (by dsimp [embedLegsArray]; rw [difPos hex, emb.injective hex.choose_spec])
          (y (emb i))
      invFun := fun x v ↦
        if hv : ∃ i : Fin k, emb i = v then
          Fin.cast (by dsimp [embedLegsArray]; rw [difPos hv]) (x hv.choose)
        else ⟨0, by dsimp [embedLegsArray]; rw [difNeg hv]; exact Nat.one_pos⟩
      left_inv := fun y ↦ funext fun v ↦ by
        by_cases hv : ∃ i : Fin k, emb i = v
        · obtain ⟨i, rfl⟩ := hv
          have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
          have hch : hex.choose = i := emb.injective hex.choose_spec
          apply Fin.ext
          dsimp only
          rw [difPos hex]
          simp only [Fin.val_cast]
          exact congrArg (fun a ↦ (y (emb a)).1) hch
        · have hd1 : (embedLegsArray emb B).dims v = 1 := by dsimp [embedLegsArray]; rw [difNeg hv]
          have := (y v).2; apply Fin.ext; dsimp [hv]; omega
      right_inv := fun x ↦ funext fun i ↦ by
        have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
        have hch : hex.choose = i := emb.injective hex.choose_spec
        apply Fin.ext; simp only [difPos hex, Fin.val_cast]
        have hv : ∀ a b : Fin k, a = b → (x a).1 = (x b).1 := by rintro _ _ rfl; rfl
        exact hv _ _ hch }
  rw [← iEquiv.sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Fin N ↦ ∃ i : Fin k, emb i = v)]
  have hnon : ∏ v ∈ Finset.univ.filter (fun v : Fin N ↦ ¬ ∃ i : Fin k, emb i = v),
      L_emb v (idx v) (y v) = 1 := by
    refine Finset.prod_eq_one fun v hv ↦ ?_
    have hnot := (Finset.mem_filter.mp hv).2
    dsimp [L_emb]; rw [difNeg hnot]; rfl
  rw [hnon, mul_one]
  have himg_eq : Finset.univ.filter (fun v : Fin N ↦ ∃ i : Fin k, emb i = v) =
      Finset.univ.map emb := by
    ext v; simp
  rw [himg_eq, Finset.prod_map]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
  have hch : hex.choose = i := emb.injective hex.choose_spec
  dsimp [L_emb, idx_k, iEquiv]
  rw [difPos hex]
  simp only [Matrix.of_apply]
  have hcast_L : ∀ (a : Fin k) (ha : a = i) (u : Fin (ad a)) (w : Fin (B.dims a)),
      L a u w = L i (Fin.cast (congrArg ad ha) u) (Fin.cast (congrArg B.dims ha) w) := by
    rintro _ rfl _ _; rfl
  exact hcast_L hex.choose hch _ _

private theorem embedLegsArray_diagArray_restrictsTo {F : Type*} [Field F] {k N : ℕ}
    [Fact (2 ≤ k)] (emb : Fin k ↪ Fin N) {r : ℕ} (hr : 0 < r) :
    (embedLegsArray emb (diagArray (R := F) k r hr)).RestrictsTo
      (diagArray (R := F) N r hr) := by
  classical
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  let i₀ : Fin k := ⟨0, by omega⟩
  have : NeZero N := ⟨by have := (emb i₀).2; omega⟩
  let n₀ : Fin N := ⟨0, by have := (emb i₀).2; omega⟩
  let L : ∀ v : Fin N,
      Matrix (Fin ((embedLegsArray emb (diagArray (R := F) k r hr)).dims v)) (Fin r) F :=
    fun v ↦
      if hv : ∃ i : Fin k, emb i = v then
        Matrix.of fun a b ↦ if a.1 = b.1 then 1 else 0
      else Matrix.of fun _ _ ↦ 1
  refine ⟨L, ?_⟩
  apply applyLocal_eq_of_entry
  intro idx
  change (∑ j : Fin N → Fin r,
      (diagArray (R := F) N r hr).entry j * ∏ v : Fin N, L v (idx v) (j v)) =
    (diagArray (R := F) k r hr).entry _
  let diagN : Fin r ↪ (Fin N → Fin r) := ⟨fun c _ ↦ c, fun c₁ c₂ h ↦ congrFun h n₀⟩
  have hd_app : ∀ (c : Fin r) (v : Fin N), diagN c v = c := fun _ _ ↦ rfl
  have hvanish : ∀ j : Fin N → Fin r, j ∉ Finset.univ.map diagN →
      (diagArray (R := F) N r hr).entry j * (∏ v : Fin N, L v (idx v) (j v)) = 0 := by
    intro j hj
    rw [PaperLib.TensorArray.diagArray_entry_eq_ite hr, ifNeg, zero_mul]
    intro hall
    exact hj (Finset.mem_map.mpr ⟨j n₀, Finset.mem_univ _, funext fun v ↦ (hall v).symm⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map diagN))
    (fun j _ hj ↦ hvanish j hj), Finset.sum_map]
  set idx_k : Fin k → Fin r := fun i ↦
    have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
    Fin.cast (by dsimp [embedLegsArray]; rw [ifPos hex]) (idx (emb i))
  have hrhs : (diagArray (R := F) k r hr).entry idx_k =
      if ∀ i : Fin k, idx_k i = idx_k i₀ then 1 else 0 :=
    PaperLib.TensorArray.diagArray_entry_eq_ite hr idx_k
  refine Eq.trans ?_ hrhs.symm
  by_cases hall : ∀ i : Fin k, idx_k i = idx_k i₀
  · rw [ifPos hall, Finset.sum_eq_single (idx_k i₀)]
    · have h1 : (diagArray (R := F) N r hr).entry (diagN (idx_k i₀)) = 1 := by
        rw [PaperLib.TensorArray.diagArray_entry_eq_ite hr]
        exact ifPos fun _ ↦ rfl
      rw [h1, one_mul]
      refine Finset.prod_eq_one fun v _ ↦ ?_
      dsimp [L]
      split_ifs with hv
      · obtain ⟨i, rfl⟩ := hv
        have hi := congrArg Fin.val (hall i)
        simp only [idx_k, Fin.val_cast] at hi
        simp [hd_app, hi, idx_k]
      · simp
    · intro c _ hc_ne
      have hne_val : (idx (emb i₀)).1 ≠ c.1 := fun h ↦ hc_ne (Fin.ext h.symm)
      rw [Finset.prod_eq_zero (Finset.mem_univ (emb i₀))
        (by simp [L, hd_app, hne_val]), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ifNeg hall]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hnot_all : ¬ ∀ i : Fin k, (idx (emb i)).1 = c.1 := by
      intro hc
      apply hall; intro i; apply Fin.ext
      simp only [idx_k, Fin.val_cast]
      rw [hc i, hc i₀]
    push Not at hnot_all
    obtain ⟨i₁, hi₁⟩ := hnot_all
    rw [Finset.prod_eq_zero (Finset.mem_univ (emb i₁))
      (by simp [L, hd_app, hi₁]), mul_zero]

/-- Lift `embedLegsArray emb` to `TensorSemiring k F → TensorSemiring N F`. -/
private noncomputable def embedLegs {F : Type*} [Field F] {k N : ℕ}
    (emb : Fin k ↪ Fin N) : TensorSemiring k F → TensorSemiring N F
  | Option.none => 0
  | Option.some q =>
    Option.some <| Quotient.lift
      (fun A : {X : TensorArray k F // X.IsNonzero} ↦
        Quotient.mk (nonzeroArrayPermSetoid N F)
          ⟨embedLegsArray emb A.1, by
            classical
            obtain ⟨x, hx⟩ := A.2
            refine ⟨fun v ↦ if hv : ∃ i, emb i = v then
              Fin.cast (by dsimp [embedLegsArray]; rw [difPos hv]) (x hv.choose)
              else ⟨0, by dsimp [embedLegsArray]; rw [difNeg hv]; exact Nat.one_pos⟩, ?_⟩
            change A.1.entry x ≠ 0 at hx
            change A.1.entry _ ≠ 0
            convert hx using 2
            funext i
            have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
            have hch : hex.choose = i := emb.injective hex.choose_spec
            apply Fin.ext; simp only [difPos hex]
            have hv : ∀ a b : Fin k, a = b → (x a).1 = (x b).1 := by rintro _ _ rfl; rfl
            exact hv _ _ hch⟩)
      (fun A B hAB ↦ Quotient.sound <| by
        classical
        obtain ⟨σ, hσ⟩ := (hAB : A.1.CoordPermEquiv B.1)
        refine ⟨fun v ↦
          if hv : ∃ i : Fin k, emb i = v then
            (finCongr (by dsimp [embedLegsArray]; rw [difPos hv])).trans
              ((σ hv.choose).trans (finCongr (by dsimp [embedLegsArray]; rw [difPos hv])))
          else finCongr (by dsimp [embedLegsArray]; rw [difNeg hv, difNeg hv]), fun idx ↦ ?_⟩
        refine (hσ _).trans ?_
        congr 1; funext i
        have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
        have hch : hex.choose = i := emb.injective hex.choose_spec
        simp only [difPos hex, Equiv.trans_apply, finCongr_apply]
        have hcast : ∀ (a : Fin k) (ha : a = i) (x : Fin (B.1.dims i)) (y : Fin (B.1.dims a)),
            x.1 = y.1 → (σ i x).1 = (σ a y).1 := by
          rintro a rfl x y hxy; exact congrArg (fun z ↦ (σ a z).1) (Fin.ext hxy)
        apply Fin.ext
        exact hcast hex.choose hch _ _ rfl)
      q

private theorem embedLegs_ofArray {F : Type*} [Field F] {k N : ℕ}
    (emb : Fin k ↪ Fin N) (A : TensorArray k F) :
    embedLegs emb (ofArray A) = ofArray (embedLegsArray emb A) := by
  by_cases hA : A.IsNonzero
  · have hEmb : (embedLegsArray emb A).IsNonzero := by
      classical
      obtain ⟨x, hx⟩ := hA
      refine ⟨fun v ↦ if hv : ∃ i, emb i = v then
        Fin.cast (by dsimp [embedLegsArray]; rw [difPos hv]) (x hv.choose)
        else ⟨0, by dsimp [embedLegsArray]; rw [difNeg hv]; exact Nat.one_pos⟩, ?_⟩
      change A.entry x ≠ 0 at hx
      change A.entry _ ≠ 0
      convert hx using 2
      funext i
      have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
      have hch : hex.choose = i := emb.injective hex.choose_spec
      apply Fin.ext; simp only [difPos hex]
      have hv : ∀ a b : Fin k, a = b → (x a).1 = (x b).1 := by rintro _ _ rfl; rfl
      exact hv _ _ hch
    have h1 : ofArray A = Option.some ⟦⟨A, hA⟩⟧ :=
      PaperLib.TensorSemiring.ofArray_eq_some hA
    have h2 : ofArray (embedLegsArray emb A) = Option.some ⟦⟨embedLegsArray emb A, hEmb⟩⟧ :=
      PaperLib.TensorSemiring.ofArray_eq_some hEmb
    rw [h1, h2]; rfl
  · have hEmb : ¬ (embedLegsArray emb A).IsNonzero := by
      rintro ⟨idx, hnz⟩
      exact hA ⟨_, hnz⟩
    have h1 : ofArray A = 0 := PaperLib.TensorSemiring.ofArray_eq_zero_iff.mpr hA
    have h2 : ofArray (embedLegsArray emb A) = 0 :=
      PaperLib.TensorSemiring.ofArray_eq_zero_iff.mpr hEmb
    rw [h1, h2]; rfl

private theorem embedLegs_mul {F : Type*} [Field F] {k N : ℕ}
    (emb : Fin k ↪ Fin N) (X Y : TensorSemiring k F) :
    embedLegs emb (X * Y) = embedLegs emb X * embedLegs emb Y := by
  by_cases hX : X = 0
  · subst hX; rw [zero_mul]; simp [embedLegs]
  · by_cases hY : Y = 0
    · subst hY; rw [mul_zero]; simp [embedLegs]
    · obtain ⟨AX, _, rfl⟩ := PaperLib.TensorSemiring.exists_rep_of_ne_zero hX
      obtain ⟨AY, _, rfl⟩ := PaperLib.TensorSemiring.exists_rep_of_ne_zero hY
      rw [← PaperLib.TensorSemiring.ofArray_kroneckerMul, embedLegs_ofArray, embedLegs_ofArray,
        embedLegs_ofArray, ← PaperLib.TensorSemiring.ofArray_kroneckerMul]
      refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv ?_
      classical
      have hd_eq : ∀ v : Fin N,
          ((embedLegsArray emb AX).kroneckerMul (embedLegsArray emb AY)).dims v =
            (embedLegsArray emb (AX.kroneckerMul AY)).dims v := fun v ↦ by
        rw [PaperLib.TensorArray.kroneckerMul_dims]
        dsimp [embedLegsArray]
        split_ifs <;> simp
      refine ⟨fun v ↦ finCongr (hd_eq v), fun idx ↦ ?_⟩
      refine (PaperLib.TensorArray.kroneckerMul_entry
          (embedLegsArray emb AX) (embedLegsArray emb AY) idx).trans
        (Eq.trans ?_ (PaperLib.TensorArray.kroneckerMul_entry AX AY _).symm)
      have hdimY : ∀ i : Fin k, (embedLegsArray emb AY).dims (emb i) = AY.dims i := fun i ↦ by
        have hex : ∃ i' : Fin k, emb i' = emb i := ⟨i, rfl⟩
        dsimp [embedLegsArray]; rw [difPos hex, emb.injective hex.choose_spec]
      exact congrArg₂ (· * ·)
        (congrArg AX.entry (funext fun i ↦ Fin.ext <| by
          change (idx (emb i)).1 / (embedLegsArray emb AY).dims (emb i) =
            (idx (emb i)).1 / AY.dims i
          rw [hdimY]))
        (congrArg AY.entry (funext fun i ↦ Fin.ext <| by
          change (idx (emb i)).1 % (embedLegsArray emb AY).dims (emb i) =
            (idx (emb i)).1 % AY.dims i
          rw [hdimY]))

private theorem embedLegs_edgeTensor {F : Type*} [Field F] {k N : ℕ}
    (emb : Fin k ↪ Fin N) {i j : Fin k} (hij : i ≠ j) {q : ℕ} (hq : 1 ≤ q) :
    embedLegs emb (edgeTensor F k i j q) = edgeTensor F N (emb i) (emb j) q := by
  have hq_pos : 0 < q := hq
  rw [edgeTensor_pos F k i j hq_pos, edgeTensor_pos F N (emb i) (emb j) hq_pos, embedLegs_ofArray]
  refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv ?_
  classical
  have hd_eq : ∀ v : Fin N,
      (subsetGhzArray (F := F) N {emb i, emb j} q hq_pos).dims v =
        (embedLegsArray emb (subsetGhzArray (F := F) k {i, j} q hq_pos)).dims v := fun v ↦ by
    rw [subsetGhzArray_dims]
    dsimp [embedLegsArray]
    by_cases hv : ∃ a : Fin k, emb a = v
    · obtain ⟨a, rfl⟩ := hv
      have hex : ∃ a' : Fin k, emb a' = emb a := ⟨a, rfl⟩
      have hch : hex.choose = a := emb.injective hex.choose_spec
      rw [difPos hex, hch]; simp [emb.injective.eq_iff]
    · have hni : v ≠ emb i := fun h ↦ hv ⟨i, h.symm⟩
      have hnj : v ≠ emb j := fun h ↦ hv ⟨j, h.symm⟩
      simp [hv, hni, hnj]
  refine ⟨fun v ↦ finCongr (hd_eq v), fun idx ↦ ?_⟩
  dsimp only [embedLegsArray]
  rw [subsetGhzArray_entry_eq_ite (Finset.mem_insert_self i {j}) hq_pos,
    subsetGhzArray_entry_eq_ite (Finset.mem_insert_self (emb i) {emb j}) hq_pos]
  simp only [Fin.val_cast, Finset.mem_insert, Finset.mem_singleton]
  have hiff : (∀ d : Fin k, d = i ∨ d = j → (idx (emb d)).1 = (idx (emb i)).1) ↔
      (∀ v : Fin N, v = emb i ∨ v = emb j → (idx v).1 = (idx (emb i)).1) := by
    constructor
    · rintro h v (rfl | rfl)
      · rfl
      · exact h j (.inr rfl)
    · rintro h d (rfl | hdj)
      · rfl
      · rw [hdj]; exact h (emb j) (.inr rfl)
  by_cases hc : ∀ v : Fin N, v = emb i ∨ v = emb j → (idx v).1 = (idx (emb i)).1
  · change (if ∀ v : Fin N, v = emb i ∨ v = emb j → (idx v).1 = (idx (emb i)).1 then (1 : F) else 0)
        = if ∀ d : Fin k, d = i ∨ d = j → (idx (emb d)).1 = (idx (emb i)).1 then 1 else 0
    rw [ifPos hc, ifPos (hiff.mpr hc)]
  · change (if ∀ v : Fin N, v = emb i ∨ v = emb j → (idx v).1 = (idx (emb i)).1 then (1 : F) else 0)
        = if ∀ d : Fin k, d = i ∨ d = j → (idx (emb d)).1 = (idx (emb i)).1 then 1 else 0
    rw [ifNeg hc, ifNeg (mt hiff.mp hc)]

private theorem asymptoticRank_embedLegs_le {F : Type*} [Field F] {k N : ℕ}
    [Fact (2 ≤ k)] [Fact (2 ≤ N)] (emb : Fin k ↪ Fin N) (T : TensorSemiring k F) :
    asymptoticRank (embedLegs emb T) ≤ asymptoticRank T := by
  have hk2 : 2 ≤ k := Fact.out
  have hN2 : 2 ≤ N := Fact.out
  have : NeZero k := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  have hmono : ∀ {X Y : TensorSemiring k F}, X ≤ Y → embedLegs emb X ≤ embedLegs emb Y := by
    intro X Y hXY
    rcases X with _ | qX <;> rcases Y with _ | qY
    · exact le_rfl
    · exact PaperLib.TensorSemiring.zero_le_all _
    · exact False.elim hXY
    · obtain ⟨AX, rfl⟩ := Quotient.exists_rep qX
      obtain ⟨AY, rfl⟩ := Quotient.exists_rep qY
      exact embedLegsArray_restrictsTo emb hXY
  have hnat_le : ∀ r : ℕ, embedLegs emb (r : TensorSemiring k F) ≤ (r : TensorSemiring N F) := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [embedLegs]
    · rw [PaperLib.TensorSemiring.natCast_eq_diagTensor, PaperLib.TensorSemiring.diagTensor_pos hr,
        PaperLib.TensorSemiring.natCast_eq_diagTensor, PaperLib.TensorSemiring.diagTensor_pos hr,
        embedLegs_ofArray]
      exact PaperLib.TensorSemiring.ofArray_le_ofArray_of_restrictsTo
        (embedLegsArray_diagArray_restrictsTo emb hr)
  have hpow : ∀ n : ℕ, embedLegs emb (T ^ n) = (embedLegs emb T) ^ n := by
    intro n
    induction n with
    | zero =>
      have h1k : (1 : TensorSemiring k F) = ofArray (diagArray k 1 Nat.one_pos) :=
        PaperLib.TensorSemiring.diagTensor_pos Nat.one_pos
      have h1N : (1 : TensorSemiring N F) = ofArray (diagArray N 1 Nat.one_pos) :=
        PaperLib.TensorSemiring.diagTensor_pos Nat.one_pos
      simp only [pow_zero]
      rw [h1k, h1N, embedLegs_ofArray]
      refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv ?_
      classical
      have hd1 : ∀ v : Fin N, (embedLegsArray emb (diagArray (R :=
        F) k 1 Nat.one_pos)).dims v = 1 :=
        fun v ↦ by dsimp [embedLegsArray]; split_ifs <;> rfl
      refine ⟨fun v ↦ finCongr (hd1 v).symm, fun idx ↦ ?_⟩
      dsimp [embedLegsArray]
      exact (PaperLib.TensorArray.diagArray_one_entry (R := F) N _).trans
        (PaperLib.TensorArray.diagArray_one_entry (R := F) k _).symm
    | succ n ih => rw [pow_succ, embedLegs_mul, ih, pow_succ]
  refine le_of_tendsto_of_tendsto
    (PaperLib.TensorSemiring.tendsto_asymptoticRank (embedLegs emb T))
    (PaperLib.TensorSemiring.tendsto_asymptoticRank T) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n _
  refine Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr ?_) (by positivity)
  rw [← hpow n, PaperLib.StrassenPreorder.abstractRank_le_iff]
  exact (hmono (PaperLib.StrassenPreorder.le_natCast_abstractRank (T ^ n))).trans (hnat_le _)

/-- **Proposition 6.9 (`prop:independent-blowup`)**: independent-blowup identity
`Γ_F(H[s_1, ..., s_k]) = Γ_F(W)` (`W_{i, j} = s_i s_j` for `(i, j) ∈ E(H)`) and uniform blowup
scaling `Γ_F(H[t, ..., t]) = t^2 Γ_F(H)`. -/
theorem prop_independent_blowup (F : Type*) [Field F] {k : ℕ} [Fact (2 ≤ k)]
    (H : _root_.SimpleGraph (Fin k)) :
    (∀ {s : Fin k → ℕ}, (∀ i, 1 ≤ s i) →
      graphExponent F (indepBlowup H s) = weightedGraphExponent F (blowupWeightMatrix H s)) ∧
    (∀ {t : ℕ}, 1 ≤ t →
      graphExponent F (indepBlowup H (fun _ ↦ t)) = (t : ℝ) ^ 2 * graphExponent F H) := by
  have hk2 : 2 ≤ k := Fact.out
  have : NeZero k := ⟨by omega⟩
  have hmain : ∀ {s : Fin k → ℕ}, (∀ i, 1 ≤ s i) →
      graphExponent F (indepBlowup H s) = weightedGraphExponent F (blowupWeightMatrix H s) := by
    intro s hs
    classical
    set N := ∑ i : Fin k, s i
    have hN2 : 2 ≤ N := by
      have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
      have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hsum_ge := Finset.sum_le_sum_of_subset hsub (f := s)
      rw [Finset.sum_pair h01] at hsum_ge
      have := hs ⟨0, by omega⟩; have := hs ⟨1, by omega⟩
      dsimp [N]; omega
    have : Fact (2 ≤ N) := ⟨hN2⟩
    have : NeZero N := ⟨by omega⟩
    let Q : Matrix (Fin k) (Fin k) ℕ :=
      Matrix.of fun i j ↦ if H.Adj i j then 2 ^ (s i * s j) else 1
    have hQ : IsDimMatrix Q :=
      { symm := by
          ext i j
          simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
          by_cases h1 : H.Adj j i
          · rw [ifPos h1, ifPos h1.symm, mul_comm]
          · rw [ifNeg h1, ifNeg (mt H.adj_symm h1)]
        diag_one := fun i ↦ by simp [Q]
        entry_pos := fun i j ↦ by
          dsimp [Q]
          split_ifs
          · exact Nat.one_le_pow _ 2 (by decide)
          · exact le_rfl }
    have hlogQ : logWeightMatrix Q = blowupWeightMatrix H s := by
      ext i j
      rw [logWeightMatrix_apply]
      dsimp [Q, blowupWeightMatrix]
      split_ifs with hadj
      · rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
          Real.logb_rpow zero_lt_two (by norm_num), Nat.cast_mul]
      · simp
    rw [(lem_weighted_spectral_formula F).2.1 (indepBlowup H s), ← hlogQ,
      (lem_weighted_spectral_formula F).1 hQ]
    suffices haR_eq : asymptoticRank (graphTensor F (indepBlowup H s) 2) =
        asymptoticRank (weightedGraphTensor F Q) by rw [haR_eq]
    refine le_antisymm ?_ ?_
    · set D : ℕ := ∏ i : Fin k, s i
      have hD_pos : 1 ≤ D := Finset.one_le_prod fun i _ ↦ hs i
      let embOf (τ : ∀ i : Fin k, Fin (s i)) : Fin k ↪ Fin N :=
        ⟨fun i ↦ blowupEquiv s ⟨i, τ i⟩,
         fun i₁ i₂ h ↦ congrArg Sigma.fst ((blowupEquiv s).injective h)⟩
      have hprod_trans :
          (∏ τ : (∀ i : Fin k, Fin (s i)), embedLegs (embOf τ) (weightedGraphTensor F Q)) =
            (graphTensor F (indepBlowup H s) 2) ^ D := by
        have hembed_wt : ∀ τ : (∀ i : Fin k, Fin (s i)),
            embedLegs (embOf τ) (weightedGraphTensor F Q) =
              ∏ p ∈ upperPairs k, edgeTensor F N (embOf τ p.1) (embOf τ p.2) (Q p.1 p.2) := by
          intro τ
          rw [weightedGraphTensor_eq_prod]
          have hprod_mul : ∀ u : Finset (Fin k × Fin k), u ⊆ upperPairs k →
              embedLegs (embOf τ) (∏ p ∈ u, edgeTensor F k p.1 p.2 (Q p.1 p.2)) =
                ∏ p ∈ u, edgeTensor F N (embOf τ p.1) (embOf τ p.2) (Q p.1 p.2) := by
            intro u hu
            induction u using Finset.induction_on with
            | empty =>
              simp only [Finset.prod_empty]
              have h1k : (1 : TensorSemiring k F) = ofArray (diagArray k 1 Nat.one_pos) :=
                PaperLib.TensorSemiring.diagTensor_pos Nat.one_pos
              have h1N : (1 : TensorSemiring N F) = ofArray (diagArray N 1 Nat.one_pos) :=
                PaperLib.TensorSemiring.diagTensor_pos Nat.one_pos
              rw [h1k, h1N, embedLegs_ofArray]
              have hd1 : ∀ v : Fin N,
                  (diagArray (R := F) N 1 Nat.one_pos).dims v =
                    (embedLegsArray (embOf τ) (diagArray (R := F) k 1 Nat.one_pos)).dims v :=
                fun v ↦ by dsimp [embedLegsArray]; split_ifs <;> rfl
              refine PaperLib.TensorSemiring.ofArray_eq_of_coordPermEquiv
                ⟨fun v ↦ finCongr (hd1 v), fun _ ↦ ?_⟩
              dsimp [embedLegsArray]
              exact (PaperLib.TensorArray.diagArray_one_entry (R := F) N _).trans
                (PaperLib.TensorArray.diagArray_one_entry (R := F) k _).symm
            | insert p u hp ih =>
              rw [Finset.prod_insert hp, embedLegs_mul,
                embedLegs_edgeTensor (embOf τ)
                  (mem_upperPairs.mp (hu (Finset.mem_insert_self p u))).ne
                  (hQ.entry_pos p.1 p.2),
                ih (fun x hx ↦ hu (Finset.mem_insert_of_mem hx)), Finset.prod_insert hp]
          exact hprod_mul (upperPairs k) (Finset.Subset.refl _)
        simp_rw [hembed_wt]
        rw [Finset.prod_comm]
        have hgt_pow : (graphTensor F (indepBlowup H s) 2) ^ D =
            ∏ p ∈ upperPairs k,
              ∏ ab : Fin (s p.1) × Fin (s p.2),
                edgeTensor F N (blowupEquiv s ⟨p.1, ab.1⟩) (blowupEquiv s ⟨p.2, ab.2⟩)
                  (if H.Adj p.1 p.2 then 2 ^ D else 1) := by
          rw [(lem_graph_multiplicative F).2.2.2 (indepBlowup H s) D (by decide)]
          have hgt_def : graphTensor F (indepBlowup H s) (2 ^ D) =
              ∏ q ∈ upperPairs N,
                edgeTensor F N q.1 q.2 (graphDimMatrix (indepBlowup H s) (2 ^ D) q.1 q.2) := by
            rw [graphTensor_eq_weightedGraphTensor, weightedGraphTensor_eq_prod]
          rw [hgt_def]
          rw [← Finset.prod_filter_mul_prod_filter_not (upperPairs N)
            (fun q ↦ blowupPart s q.1 ≠ blowupPart s q.2)]
          have hsame : ∏ q ∈ (upperPairs N).filter (fun q ↦ ¬ blowupPart s q.1 ≠ blowupPart s q.2),
              edgeTensor F N q.1 q.2 (graphDimMatrix (indepBlowup H s) (2 ^ D) q.1 q.2) = 1 := by
            refine Finset.prod_eq_one fun q hq ↦ ?_
            have heq_p : blowupPart s q.1 = blowupPart s q.2 :=
              not_not.mp (Finset.mem_filter.mp hq).2
            have hna : ¬ H.Adj (blowupPart s q.1) (blowupPart s q.2) := by
              rw [heq_p]; exact H.loopless.irrefl _
            simp [hna]
          rw [hsame, mul_one]
          have hrhs_sig :
              (∏ p ∈ upperPairs k,
                ∏ ab : Fin (s p.1) × Fin (s p.2),
                  edgeTensor F N (blowupEquiv s ⟨p.1, ab.1⟩) (blowupEquiv s ⟨p.2, ab.2⟩)
                    (if H.Adj p.1 p.2 then 2 ^ D else 1)) =
              ∏ x ∈ (upperPairs k).sigma
                  (fun p ↦ (Finset.univ : Finset (Fin (s p.1) × Fin (s p.2)))),
                edgeTensor F N (blowupEquiv s ⟨x.1.1, x.2.1⟩) (blowupEquiv s ⟨x.1.2, x.2.2⟩)
                  (if H.Adj x.1.1 x.1.2 then 2 ^ D else 1) :=
            Finset.prod_sigma' _ _ _
          refine Eq.trans ?_ hrhs_sig.symm
          refine (Finset.prod_bij
            (fun ⟨p, ab⟩ _ ↦
              let u := blowupEquiv s ⟨p.1, ab.1⟩
              let v := blowupEquiv s ⟨p.2, ab.2⟩
              if u < v then (u, v) else (v, u))
            (fun ⟨p, ab⟩ hp ↦ ?_)
            (fun ⟨p₁, ab₁⟩ h₁ ⟨p₂, ab₂⟩ h₂ heq ↦ ?_)
            (fun ⟨u, v⟩ huv ↦ ?_)
            (fun ⟨p, ab⟩ hp ↦ ?_)).symm
          · have hp_lt : p.1 < p.2 := mem_upperPairs.mp (Finset.mem_sigma.mp hp).1
            set u := blowupEquiv s ⟨p.1, ab.1⟩
            set v := blowupEquiv s ⟨p.2, ab.2⟩
            have huv_ne : u ≠ v :=
              fun h ↦ hp_lt.ne (congrArg Sigma.fst ((blowupEquiv s).injective h))
            have hpu : blowupPart s u = p.1 := by simp [u, blowupPart]
            have hpv : blowupPart s v = p.2 := by simp [v, blowupPart]
            dsimp only
            split_ifs with hlt
            · exact Finset.mem_filter.mpr ⟨mem_upperPairs.mpr hlt, by rw [hpu, hpv]; exact hp_lt.ne⟩
            · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv_ne.symm
              refine Finset.mem_filter.mpr ⟨mem_upperPairs.mpr hgt, ?_⟩
              rw [hpv, hpu]; exact hp_lt.ne.symm
          · have hp₁ := mem_upperPairs.mp (Finset.mem_sigma.mp h₁).1
            have hp₂ := mem_upperPairs.mp (Finset.mem_sigma.mp h₂).1
            dsimp only at heq
            set u₁ := blowupEquiv s ⟨p₁.1, ab₁.1⟩; set v₁ := blowupEquiv s ⟨p₁.2, ab₁.2⟩
            set u₂ := blowupEquiv s ⟨p₂.1, ab₂.1⟩; set v₂ := blowupEquiv s ⟨p₂.2, ab₂.2⟩
            have hset : ({u₁, v₁} : Finset (Fin N)) = {u₂, v₂} := by
              split_ifs at heq with c1 c2 c2
              · obtain ⟨ha, hb⟩ := Prod.mk.inj heq; rw [ha, hb]
              · obtain ⟨ha, hb⟩ := Prod.mk.inj heq; rw [ha, hb, Finset.pair_comm]
              · obtain ⟨ha, hb⟩ := Prod.mk.inj heq; rw [ha, hb, Finset.pair_comm]
              · obtain ⟨ha, hb⟩ := Prod.mk.inj heq; rw [ha, hb]
            have hu1_mem : u₁ ∈ ({u₂, v₂} : Finset (Fin N)) := hset ▸ Finset.mem_insert_self u₁ {v₁}
            have hv1_mem : v₁ ∈ ({u₂, v₂} : Finset (Fin N)) :=
              hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
            rcases Finset.mem_insert.mp hu1_mem with hu12 | hu1v2 <;>
              rcases Finset.mem_insert.mp hv1_mem with hv1u2 | hv12
            · exfalso
              exact hp₁.ne (congrArg Sigma.fst ((blowupEquiv s).injective (hu12.trans hv1u2.symm)))
            · rw [Finset.mem_singleton] at hv12
              have eq1 := (blowupEquiv s).injective hu12
              have eq2 := (blowupEquiv s).injective hv12
              rcases p₁ with ⟨p11, p12⟩; rcases p₂ with ⟨p21, p22⟩
              rcases ab₁ with ⟨a1, b1⟩; rcases ab₂ with ⟨a2, b2⟩
              dsimp at eq1 eq2
              cases eq1; cases eq2; rfl
            · rw [Finset.mem_singleton] at hu1v2
              have eq1 := congrArg Sigma.fst ((blowupEquiv s).injective hu1v2)
              have eq2 := congrArg Sigma.fst ((blowupEquiv s).injective hv1u2)
              dsimp at eq1 eq2; exfalso; rw [eq1, eq2] at hp₁; exact lt_asymm hp₁ hp₂
            · rw [Finset.mem_singleton] at hu1v2 hv12
              exfalso; have := hu1v2.trans hv12.symm
              exact hp₁.ne (congrArg Sigma.fst ((blowupEquiv s).injective this))
          · obtain ⟨huv_lt, hp_ne⟩ := Finset.mem_filter.mp huv
            set su := (blowupEquiv s).symm u
            set sv := (blowupEquiv s).symm v
            have hsu : blowupEquiv s su = u := (blowupEquiv s).apply_symm_apply u
            have hsv : blowupEquiv s sv = v := (blowupEquiv s).apply_symm_apply v
            rcases lt_or_gt_of_ne hp_ne with hlt | hgt
            · refine ⟨⟨(su.1, sv.1), (su.2, sv.2)⟩,
                Finset.mem_sigma.mpr ⟨mem_upperPairs.mpr hlt, Finset.mem_univ _⟩, ?_⟩
              dsimp only; rw [Sigma.eta, Sigma.eta, hsu, hsv, ifPos (mem_upperPairs.mp huv_lt)]
            · refine ⟨⟨(sv.1, su.1), (sv.2, su.2)⟩,
                Finset.mem_sigma.mpr ⟨mem_upperPairs.mpr hgt, Finset.mem_univ _⟩, ?_⟩
              dsimp only; rw [Sigma.eta, Sigma.eta, hsv, hsu,
                ifNeg (not_lt.mpr (mem_upperPairs.mp huv_lt).le)]
          · have hp_lt : p.1 < p.2 := mem_upperPairs.mp (Finset.mem_sigma.mp hp).1
            set u := blowupEquiv s ⟨p.1, ab.1⟩
            set v := blowupEquiv s ⟨p.2, ab.2⟩
            have hadj_iff : (indepBlowup H s).Adj u v ↔ H.Adj p.1 p.2 := by
              simp [indepBlowup, blowupPart, u, v]
            dsimp only
            by_cases hlt : u < v
            · change edgeTensor F N u v _ = edgeTensor F N (if u < v then (u, v) else (v, u)).1
                (if u < v then (u, v) else (v, u)).2
                (graphDimMatrix (indepBlowup H s) (2 ^ D) (if u < v then (u, v) else (v, u)).1
                  (if u < v then (u, v) else (v, u)).2)
              rw [ifPos hlt]
              simp only [graphDimMatrix_apply, hadj_iff]
            · change edgeTensor F N u v _ = edgeTensor F N (if u < v then (u, v) else (v, u)).1
                (if u < v then (u, v) else (v, u)).2
                (graphDimMatrix (indepBlowup H s) (2 ^ D) (if u < v then (u, v) else (v, u)).1
                  (if u < v then (u, v) else (v, u)).2)
              rw [ifNeg hlt]
              simp only [graphDimMatrix_apply, (indepBlowup H s).adj_comm, hadj_iff]
              rw [edgeTensor_symm]
        rw [hgt_pow]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_lt := mem_upperPairs.mp hp
        have hp_ne := hp_lt.ne
        by_cases hadj : H.Adj p.1 p.2
        · have hQp : Q p.1 p.2 = 2 ^ (s p.1 * s p.2) := by simp [Q, hadj]
          rw [hQp]
          simp only [ifPos hadj]
          let proj : (∀ i : Fin k, Fin (s i)) → Fin (s p.1) × Fin (s p.2) :=
            fun τ ↦ (τ p.1, τ p.2)
          rw [← Finset.prod_fiberwise_of_maps_to (g := proj) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.prod_congr rfl fun ab _ ↦ ?_
          have hval : ∀ τ ∈ Finset.univ.filter (fun τ ↦ proj τ = ab),
              edgeTensor F N (embOf τ p.1) (embOf τ p.2) (2 ^ (s p.1 * s p.2)) =
                edgeTensor F N (blowupEquiv s ⟨p.1, ab.1⟩) (blowupEquiv s ⟨p.2, ab.2⟩)
                  (2 ^ (s p.1 * s p.2)) := by
            intro τ hτ
            obtain ⟨h1, h2⟩ := Prod.mk.inj (Finset.mem_filter.mp hτ).2
            change edgeTensor F N (blowupEquiv s ⟨p.1, τ p.1⟩)
              (blowupEquiv s ⟨p.2, τ p.2⟩) (2 ^ (s p.1 * s p.2)) = _
            rw [h1, h2]
          rw [Finset.prod_congr rfl hval, Finset.prod_const]
          let fibEquiv : {τ : ∀ i : Fin k, Fin (s i) // proj τ = ab} ≃
              (∀ i : {r : Fin k // r ≠ p.1 ∧ r ≠ p.2}, Fin (s i.1)) :=
            { toFun := fun τ i ↦ τ.1 i.1
              invFun := fun f ↦
                ⟨fun r ↦ if hr1 : r = p.1 then hr1 ▸ ab.1
                  else if hr2 : r = p.2 then hr2 ▸ ab.2
                  else f ⟨r, hr1, hr2⟩,
                 Prod.ext (by dsimp [proj]; simp) (by dsimp [proj]; simp [hp_ne.symm])⟩
              left_inv := fun ⟨τ, hτ⟩ ↦ Subtype.ext <| funext fun r ↦ by
                obtain ⟨h1, h2⟩ := Prod.mk.inj hτ
                by_cases hr1 : r = p.1
                · subst hr1; simp [h1]
                · by_cases hr2 : r = p.2
                  · subst hr2; simp [hp_ne.symm, h2]
                  · simp [hr1, hr2]
              right_inv := fun f ↦ funext fun ⟨r, hr1, hr2⟩ ↦ by simp [hr1, hr2] }
          have hfib_card : (Finset.univ.filter (fun τ ↦ proj τ = ab)).card =
              ∏ r ∈ (Finset.univ.erase p.1).erase p.2, s r := by
            have hc1 : (Finset.univ.filter (fun τ ↦ proj τ = ab)).card =
                Fintype.card {τ : ∀ i : Fin k, Fin (s i) // proj τ = ab} :=
              (Fintype.card_subtype _).symm
            rw [hc1, Fintype.card_congr fibEquiv, Fintype.card_pi]
            simp only [Fintype.card_fin]
            rw [← Finset.prod_coe_sort ((Finset.univ.erase p.1).erase p.2)]
            exact Fintype.prod_equiv
              { toFun := fun i ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2.2,
                  Finset.mem_erase.mpr ⟨i.2.1, Finset.mem_univ _⟩⟩⟩
                invFun := fun i ↦ ⟨i.1, (Finset.mem_erase.mp (Finset.mem_erase.mp i.2).2).1,
                  (Finset.mem_erase.mp i.2).1⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
              _ _ (fun _ ↦ rfl)
          have hD_split : (Finset.univ.filter (fun τ ↦ proj τ = ab)).card * (s p.1 * s p.2) =
            D := by
            rw [hfib_card]
            dsimp [D]
            rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ p.1),
              ← Finset.mul_prod_erase (Finset.univ.erase p.1) s
                (Finset.mem_erase.mpr ⟨hp_ne.symm, Finset.mem_univ p.2⟩)]
            ring
          have hedge_pow : ∀ (u v : Fin N) (q₀ c : ℕ), 1 ≤ q₀ →
              (edgeTensor F N u v q₀) ^ c = edgeTensor F N u v (q₀ ^ c) := by
            intro u v q₀ c hq₀
            induction c with
            | zero => simp
            | succ c ih =>
              rw [pow_succ, ih, edgeTensor_mul_eq F (Nat.one_le_pow c q₀ hq₀) hq₀, pow_succ]
          rw [hedge_pow _ _ _ _ (Nat.one_le_pow _ 2 (by decide)), ← pow_mul,
            mul_comm (s p.1 * s p.2), hD_split]
        · have hQp : Q p.1 p.2 = 1 := by simp [Q, hadj]
          rw [hQp]; simp [hadj]
      obtain ⟨⟨Φ, hΦ⟩, _⟩ :=
        PaperLib.TensorSemiring.isGreatest_spectralPoint_eval (graphTensor F (indepBlowup H s) 2)
      dsimp only at hΦ
      have hΦ_pow : (asymptoticRank (graphTensor F (indepBlowup H s) 2)) ^ D ≤
          (asymptoticRank (weightedGraphTensor F Q)) ^ D := by
        have hΦ' : Φ (graphTensor F (indepBlowup H s) 2) =
            asymptoticRank (graphTensor F (indepBlowup H s) 2) := hΦ
        rw [← hΦ', ← Φ.map_pow, ← hprod_trans, spectralPoint_map_prod]
        calc ∏ τ : (∀ i : Fin k, Fin (s i)), Φ (embedLegs (embOf τ) (weightedGraphTensor F Q))
            ≤ ∏ τ : (∀ i : Fin k, Fin (s i)),
                asymptoticRank (weightedGraphTensor F Q) := by
              refine Finset.prod_le_prod₀ (fun τ _ ↦ Φ.apply_nonneg _) fun τ _ ↦ ?_
              exact (PaperLib.StrassenPreorder.spectralPoint_le_asymptoticRank Φ _).trans
                (asymptoticRank_embedLegs_le (embOf τ) _)
          _ = (asymptoticRank (weightedGraphTensor F Q)) ^ D := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_pi]
              simp [D]
      have haR_nn : 0 ≤ asymptoticRank (weightedGraphTensor F Q) :=
        PaperLib.StrassenPreorder.asymptoticRank_nonneg _
      have haR_G_nn : 0 ≤ asymptoticRank (graphTensor F (indepBlowup H s) 2) :=
        PaperLib.StrassenPreorder.asymptoticRank_nonneg _
      have hrpow := Real.rpow_le_rpow (pow_nonneg haR_G_nn D) hΦ_pow
        (inv_nonneg.mpr (Nat.cast_nonneg D))
      rwa [Real.pow_rpow_inv_natCast haR_G_nn (by omega),
        Real.pow_rpow_inv_natCast haR_nn (by omega)] at hrpow
    · have hgrp_eq : groupLegs (blowupPart s) (graphTensor F (indepBlowup H s) 2) =
          weightedGraphTensor F Q := by
        have hgt_def : graphTensor F (indepBlowup H s) 2 =
            ∏ q ∈ upperPairs N,
              edgeTensor F N q.1 q.2 (graphDimMatrix (indepBlowup H s) 2 q.1 q.2) := by
          rw [graphTensor_eq_weightedGraphTensor, weightedGraphTensor_eq_prod]
        rw [hgt_def, groupLegs_prod]
        rw [← Finset.prod_filter_mul_prod_filter_not (upperPairs N)
          (fun q ↦ blowupPart s q.1 ≠ blowupPart s q.2)]
        have hsame : ∏ q ∈ (upperPairs N).filter (fun q ↦ ¬ blowupPart s q.1 ≠ blowupPart s q.2),
            groupLegs (blowupPart s)
              (edgeTensor F N q.1 q.2 (graphDimMatrix (indepBlowup H s) 2 q.1 q.2)) = 1 := by
          refine Finset.prod_eq_one fun q hq ↦ ?_
          have heq_p : blowupPart s q.1 = blowupPart s q.2 := not_not.mp (Finset.mem_filter.mp hq).2
          have hna : ¬ H.Adj (blowupPart s q.1) (blowupPart s q.2) := by
            rw [heq_p]; exact H.loopless.irrefl _
          simp [hna, groupLegs_one]
        rw [hsame, mul_one]
        rw [weightedGraphTensor_eq_prod]
        have hbij : ∏ q ∈ (upperPairs N).filter (fun q ↦ blowupPart s q.1 ≠ blowupPart s q.2),
            groupLegs (blowupPart s)
              (edgeTensor F N q.1 q.2 (graphDimMatrix (indepBlowup H s) 2 q.1 q.2)) =
            ∏ p ∈ upperPairs k, ∏ _ : Fin (s p.1) × Fin (s p.2),
              edgeTensor F k p.1 p.2 (if H.Adj p.1 p.2 then 2 else 1) := by
          have hrhs_sig :
              (∏ p ∈ upperPairs k, ∏ _ : Fin (s p.1) × Fin (s p.2),
                edgeTensor F k p.1 p.2 (if H.Adj p.1 p.2 then 2 else 1)) =
              ∏ x ∈ (upperPairs k).sigma
                  (fun p ↦ (Finset.univ : Finset (Fin (s p.1) × Fin (s p.2)))),
                edgeTensor F k x.1.1 x.1.2 (if H.Adj x.1.1 x.1.2 then 2 else 1) :=
            Finset.prod_sigma' _ _ _
          refine Eq.trans ?_ hrhs_sig.symm
          refine (Finset.prod_bij
            (fun ⟨p, ab⟩ _ ↦
              let u := blowupEquiv s ⟨p.1, ab.1⟩
              let v := blowupEquiv s ⟨p.2, ab.2⟩
              if u < v then (u, v) else (v, u))
            (fun ⟨p, ab⟩ hp ↦ ?_)
            (fun ⟨p₁, ab₁⟩ h₁ ⟨p₂, ab₂⟩ h₂ heq ↦ ?_)
            (fun ⟨u, v⟩ huv ↦ ?_)
            (fun ⟨p, ab⟩ hp ↦ ?_)).symm
          · have hp_lt : p.1 < p.2 := mem_upperPairs.mp (Finset.mem_sigma.mp hp).1
            set u := blowupEquiv s ⟨p.1, ab.1⟩; set v := blowupEquiv s ⟨p.2, ab.2⟩
            have huv_ne : u ≠ v :=
              fun h ↦ hp_lt.ne (congrArg Sigma.fst ((blowupEquiv s).injective h))
            have hpu : blowupPart s u = p.1 := by simp [u, blowupPart]
            have hpv : blowupPart s v = p.2 := by simp [v, blowupPart]
            dsimp only; split_ifs with hlt
            · exact Finset.mem_filter.mpr ⟨mem_upperPairs.mpr hlt, by rw [hpu, hpv]; exact hp_lt.ne⟩
            · have hgt : v < u := lt_of_le_of_ne (not_lt.mp hlt) huv_ne.symm
              refine Finset.mem_filter.mpr ⟨mem_upperPairs.mpr hgt, ?_⟩
              rw [hpv, hpu]; exact hp_lt.ne.symm
          · have hp₁ := mem_upperPairs.mp (Finset.mem_sigma.mp h₁).1
            have hp₂ := mem_upperPairs.mp (Finset.mem_sigma.mp h₂).1
            dsimp only at heq
            set u₁ := blowupEquiv s ⟨p₁.1, ab₁.1⟩; set v₁ := blowupEquiv s ⟨p₁.2, ab₁.2⟩
            set u₂ := blowupEquiv s ⟨p₂.1, ab₂.1⟩; set v₂ := blowupEquiv s ⟨p₂.2, ab₂.2⟩
            have hset : ({u₁, v₁} : Finset (Fin N)) = {u₂, v₂} := by
              split_ifs at heq with c1 c2 c2
              · obtain ⟨ha, hb⟩ := Prod.mk.inj heq; rw [ha, hb]
              · obtain ⟨ha, hb⟩ := Prod.mk.inj heq; rw [ha, hb, Finset.pair_comm]
              · obtain ⟨ha, hb⟩ := Prod.mk.inj heq; rw [ha, hb, Finset.pair_comm]
              · obtain ⟨ha, hb⟩ := Prod.mk.inj heq; rw [ha, hb]
            have hu1_mem : u₁ ∈ ({u₂, v₂} : Finset (Fin N)) := hset ▸ Finset.mem_insert_self u₁ {v₁}
            have hv1_mem : v₁ ∈ ({u₂, v₂} : Finset (Fin N)) :=
              hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
            rcases Finset.mem_insert.mp hu1_mem with hu12 | hu1v2 <;>
              rcases Finset.mem_insert.mp hv1_mem with hv1u2 | hv12
            · exfalso
              exact hp₁.ne (congrArg Sigma.fst ((blowupEquiv s).injective (hu12.trans hv1u2.symm)))
            · rw [Finset.mem_singleton] at hv12
              have eq1 := (blowupEquiv s).injective hu12
              have eq2 := (blowupEquiv s).injective hv12
              rcases p₁ with ⟨p11, p12⟩; rcases p₂ with ⟨p21, p22⟩
              rcases ab₁ with ⟨a1, b1⟩; rcases ab₂ with ⟨a2, b2⟩
              dsimp at eq1 eq2
              cases eq1; cases eq2; rfl
            · rw [Finset.mem_singleton] at hu1v2
              have eq1 := congrArg Sigma.fst ((blowupEquiv s).injective hu1v2)
              have eq2 := congrArg Sigma.fst ((blowupEquiv s).injective hv1u2)
              dsimp at eq1 eq2; exfalso; rw [eq1, eq2] at hp₁; exact lt_asymm hp₁ hp₂
            · rw [Finset.mem_singleton] at hu1v2 hv12
              exfalso
              exact hp₁.ne
                (congrArg Sigma.fst ((blowupEquiv s).injective (hu1v2.trans hv12.symm)))
          · obtain ⟨huv_lt, hp_ne⟩ := Finset.mem_filter.mp huv
            set su := (blowupEquiv s).symm u; set sv := (blowupEquiv s).symm v
            have hsu : blowupEquiv s su = u := (blowupEquiv s).apply_symm_apply u
            have hsv : blowupEquiv s sv = v := (blowupEquiv s).apply_symm_apply v
            rcases lt_or_gt_of_ne hp_ne with hlt | hgt
            · refine ⟨⟨(su.1, sv.1), (su.2, sv.2)⟩,
                Finset.mem_sigma.mpr ⟨mem_upperPairs.mpr hlt, Finset.mem_univ _⟩, ?_⟩
              dsimp only; rw [Sigma.eta, Sigma.eta, hsu, hsv, ifPos (mem_upperPairs.mp huv_lt)]
            · refine ⟨⟨(sv.1, su.1), (sv.2, su.2)⟩,
                Finset.mem_sigma.mpr ⟨mem_upperPairs.mpr hgt, Finset.mem_univ _⟩, ?_⟩
              dsimp only; rw [Sigma.eta, Sigma.eta, hsv, hsu,
                ifNeg (not_lt.mpr (mem_upperPairs.mp huv_lt).le)]
          · have hp_lt : p.1 < p.2 := mem_upperPairs.mp (Finset.mem_sigma.mp hp).1
            set u := blowupEquiv s ⟨p.1, ab.1⟩; set v := blowupEquiv s ⟨p.2, ab.2⟩
            have hpu : blowupPart s u = p.1 := by simp [u, blowupPart]
            have hpv : blowupPart s v = p.2 := by simp [v, blowupPart]
            have hadj_iff : (indepBlowup H s).Adj u v ↔ H.Adj p.1 p.2 := by
              simp [indepBlowup, hpu, hpv]
            dsimp only
            by_cases hlt : u < v
            · change edgeTensor F k p.1 p.2 _ = groupLegs (blowupPart s)
                (edgeTensor F N (if u < v then (u, v) else (v, u)).1
                  (if u < v then (u, v) else (v, u)).2
                  (graphDimMatrix (indepBlowup H s) 2 (if u < v then (u, v) else (v, u)).1
                    (if u < v then (u, v) else (v, u)).2))
              rw [ifPos hlt,
                groupLegs_edgeTensor_of_ne (blowupPart s) (by rw [hpu, hpv]; exact hp_lt.ne)
                  (by rw [graphDimMatrix_apply]; split_ifs <;> decide)]
              simp only [hpu, hpv, graphDimMatrix_apply, hadj_iff]
            · change edgeTensor F k p.1 p.2 _ = groupLegs (blowupPart s)
                (edgeTensor F N (if u < v then (u, v) else (v, u)).1
                  (if u < v then (u, v) else (v, u)).2
                  (graphDimMatrix (indepBlowup H s) 2 (if u < v then (u, v) else (v, u)).1
                    (if u < v then (u, v) else (v, u)).2))
              rw [ifNeg hlt,
                groupLegs_edgeTensor_of_ne (blowupPart s) (by rw [hpv, hpu]; exact hp_lt.ne.symm)
                  (by rw [graphDimMatrix_apply]; split_ifs <;> decide)]
              simp only [hpv, hpu, graphDimMatrix_apply, (indepBlowup H s).adj_comm, hadj_iff]
              rw [edgeTensor_symm]
        rw [hbij]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hp_ne := (mem_upperPairs.mp hp).ne
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
        by_cases hadj : H.Adj p.1 p.2
        · simp only [ifPos hadj, Q, Matrix.of_apply]
          have hedge_pow : ∀ c : ℕ,
              (edgeTensor F k p.1 p.2 2) ^ c = edgeTensor F k p.1 p.2 (2 ^ c) := by
            intro c
            induction c with
            | zero => simp
            | succ c ih =>
              rw [pow_succ, ih, edgeTensor_mul_eq F (Nat.one_le_pow c 2 (by decide))
                (by decide), pow_succ]
          exact hedge_pow (s p.1 * s p.2)
        · simp [hadj, Q]
      rw [← hgrp_eq]
      exact asymptoticRank_groupLegs_le (blowupPart s) _
  refine ⟨hmain, fun {t} ht ↦ ?_⟩
  rw [hmain (fun _ ↦ ht)]
  have hscale : blowupWeightMatrix H (fun _ ↦ t) = ((t : ℝ) ^ 2) • graphWeightMatrix H := by
    ext i j
    by_cases hadj : H.Adj i j
    · simp [blowupWeightMatrix, hadj, graphWeightMatrix_apply_of_adj hadj, sq]
    · simp [blowupWeightMatrix, hadj, graphWeightMatrix_apply_of_not_adj hadj]
  rw [hscale, (lem_weighted_spectral_formula F).2.2.2.1 ((t : ℝ) ^ 2) _ (by positivity)]
  rfl

end Papers.arxiv_2610_34273
