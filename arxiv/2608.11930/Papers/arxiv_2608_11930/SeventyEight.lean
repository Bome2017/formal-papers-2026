module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Ivanov, "Nonisomorphic Graphs Can
   Share an Arbitrarily Large Fraction of Their Vertex-Deleted Cards", arXiv:2608.11930,
   https://arxiv.org/abs/2608.11930. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_11930.SeventyEightGadget

import Mathlib.Tactic.FinCases

/-!
# The 78-Vertex Counterexample to the Strong Reconstruction Conjecture (`arXiv:2608.11930`)

Constructs the explicit 78-vertex pair `(G, H)` from the 4-port parity selector in
`Papers.arxiv_2608_11930.SeventyEightGadget`, proves connectivity, nonisomorphism, equal degree
sequences, and common-card overlap `51 > 50 = Q(78)`, and proves the exact
equality `b(G, H) = 51` (`\label{tab:checks}` row 1).

## Main declarations

* `Papers.arxiv_2608_11930.sizeG`, `Papers.arxiv_2608_11930.sizeH`,
  `Papers.arxiv_2608_11930.graph78G`, `Papers.arxiv_2608_11930.graph78H`:
  the 78-vertex graphs `G = S_4(15, 16, 17, 18)` and `H = S_4(16, 15, 17, 18)` on `Fin 78`.
* `Papers.arxiv_2608_11930.graph78G_connected`, `Papers.arxiv_2608_11930.graph78H_connected`,
  `Papers.arxiv_2608_11930.graph78_not_iso`,
  `Papers.arxiv_2608_11930.graph78_sameDegreeSequence`,
  `Papers.arxiv_2608_11930.graph78_deckOverlap_ge`,
  `Papers.arxiv_2608_11930.graph78_deckOverlap_gt_bbfQ`, `Papers.arxiv_2608_11930.thm_78`:
  connected nonisomorphic 78-vertex graphs with equal degree sequences and deck overlap
  `51 > 50 = Q(78)`.
* `Papers.arxiv_2608_11930.graph78_deckOverlap_eq`:
  exact deck overlap `b(graph78G, graph78H) = 51` (`\label{tab:checks}` row 1).

## Source correspondence

Corresponds to `Common_Card_Overlap_Fixed_r_v4.tex`:
* `\label{thm:78}`: `sizeG`, `sizeH`, `graph78G`, `graph78H`, `graph78G_connected`,
  `graph78H_connected`, `graph78_not_iso`, `graph78_sameDegreeSequence`, `graph78_deckOverlap_ge`,
  `graph78_deckOverlap_gt_bbfQ`, `thm_78`.
* Verification table (`\label{tab:checks}`, row 1): `graph78_deckOverlap_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_11930

/-! ### Construction of the 78-Vertex Pair -/

/-- Port-class size vector `(15, 16, 17, 18)` for `graph78G`. -/
def sizeG : Fin 4 → ℕ
  | 0 => 15 | 1 => 16 | 2 => 17 | 3 => 18

/-- Port-class size vector `(16, 15, 17, 18)` for `graph78H`. -/
def sizeH : Fin 4 → ℕ
  | 0 => 16 | 1 => 15 | 2 => 17 | 3 => 18

/-- The 4-port blowup with port sizes `sizeG` has `78` vertices. -/
theorem card_blowup4Vertex_sizeG : Fintype.card (Blowup4Vertex sizeG) = 78 := by
  rw [card_blowup4Vertex, Fin.sum_univ_four]; decide

/-- The 4-port blowup with port sizes `sizeH` has `78` vertices. -/
theorem card_blowup4Vertex_sizeH : Fintype.card (Blowup4Vertex sizeH) = 78 := by
  rw [card_blowup4Vertex, Fin.sum_univ_four]; decide

/-- Vertex equivalence between `Fin 78` and `Blowup4Vertex sizeG`. -/
noncomputable def equiv78G : Fin 78 ≃ Blowup4Vertex sizeG :=
  (Fintype.equivFinOfCardEq card_blowup4Vertex_sizeG).symm

/-- Vertex equivalence between `Fin 78` and `Blowup4Vertex sizeH`. -/
noncomputable def equiv78H : Fin 78 ≃ Blowup4Vertex sizeH :=
  (Fintype.equivFinOfCardEq card_blowup4Vertex_sizeH).symm

/-- The 78-vertex graph `G` with port-class sizes `(15, 16, 17, 18)`. -/
noncomputable def graph78G : SimpleGraph (Fin 78) :=
  (blowup4Graph sizeG).comap equiv78G

/-- The 78-vertex graph `H` with port-class sizes `(16, 15, 17, 18)`. -/
noncomputable def graph78H : SimpleGraph (Fin 78) :=
  (blowup4Graph sizeH).comap equiv78H

/-- Graph isomorphism between `graph78G` and `blowup4Graph sizeG`. -/
noncomputable def graph78GIso : graph78G ≃g blowup4Graph sizeG :=
  SimpleGraph.Iso.comap equiv78G (blowup4Graph sizeG)

/-- Graph isomorphism between `graph78H` and `blowup4Graph sizeH`. -/
noncomputable def graph78HIso : graph78H ≃g blowup4Graph sizeH :=
  SimpleGraph.Iso.comap equiv78H (blowup4Graph sizeH)

/-! ### Main Theorem (`thm:78`) -/

/-- The 78-vertex graph `graph78G` is connected. -/
theorem graph78G_connected : graph78G.Connected :=
  graph78GIso.connected_iff.mpr (blowup4Graph_connected sizeG)

/-- The 78-vertex graph `graph78H` is connected. -/
theorem graph78H_connected : graph78H.Connected :=
  graph78HIso.connected_iff.mpr (blowup4Graph_connected sizeH)

private lemma perm_swap01_of_sizes {a b : Fin 4 → ℕ} {τ : Equiv.Perm (Fin 4)}
    (ha : ∀ i, a i = b (τ i)) (huniq : ∀ i j : Fin 4, a i = b j → j = Equiv.swap 0 1 i) :
    τ = Equiv.swap 0 1 := by
  ext i; exact congrArg Fin.val (huniq i (τ i) (ha i))

/-- The 78-vertex graphs `graph78G` and `graph78H` are nonisomorphic. -/
theorem graph78_not_iso : IsEmpty (graph78G ≃g graph78H) := by
  refine ⟨fun φ ↦ ?_⟩
  have hiso : Nonempty (blowup4Graph sizeG ≃g blowup4Graph sizeH) :=
    ⟨graph78GIso.symm.trans (φ.trans graph78HIso)⟩
  obtain ⟨τ, hτ, hsizes⟩ :=
    (blowup4_iso_iff (fun i ↦ by fin_cases i <;> decide)
      (fun i ↦ by fin_cases i <;> decide)).mp hiso
  have hswap : τ = Equiv.swap 0 1 :=
    perm_swap01_of_sizes hsizes
      (by decide : ∀ i j : Fin 4, sizeG i = sizeH j → j = Equiv.swap 0 1 i)
  rw [hswap, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)] at hτ
  cases hτ

private lemma sizeG_swap01 (i : Fin 4) : sizeG i = sizeH (Equiv.swap 0 1 i) := by
  fin_cases i <;> rfl

/-- The 78-vertex graphs `graph78G` and `graph78H` have the same degree sequence. -/
theorem graph78_sameDegreeSequence : SimpleGraph.SameDegreeSequence graph78G graph78H := by
  have h1 : SimpleGraph.SameDegreeSequence graph78G (blowup4Graph sizeG) :=
    graph78GIso.sameDegreeSequence
  have h2 : SimpleGraph.SameDegreeSequence (blowup4Graph sizeH) graph78H :=
    graph78HIso.symm.sameDegreeSequence
  have hmid : SimpleGraph.SameDegreeSequence (blowup4Graph sizeG) (blowup4Graph sizeH) := by
    let e : Blowup4Vertex sizeG ≃ Blowup4Vertex sizeH :=
      { toFun := fun
          | .port i k => .port (Equiv.swap 0 1 i) (Fin.cast (sizeG_swap01 i) k)
          | .pair q => .pair (pairMap (Equiv.swap 0 1) q)
          | .sel s => .sel s
        invFun := fun
          | .port j l =>
            .port (Equiv.swap 0 1 j)
              (Fin.cast (by rw [sizeG_swap01 (Equiv.swap 0 1 j), Equiv.swap_apply_self]) l)
          | .pair q => .pair (pairMap (Equiv.swap 0 1) q)
          | .sel s => .sel s
        left_inv := fun x ↦ by
          cases x with
          | port i k => exact port_eq_of_eq (Equiv.swap_apply_self 0 1 i) rfl
          | pair q =>
            have hsq : pairMap (Equiv.swap 0 1) (pairMap (Equiv.swap 0 1) q) = q := by
              rw [← pairMap_mul]; simp
            exact congrArg Blowup4Vertex.pair hsq
          | sel s => rfl
        right_inv := fun x ↦ by
          cases x with
          | port j l => exact port_eq_of_eq (Equiv.swap_apply_self 0 1 j) rfl
          | pair q =>
            have hsq : pairMap (Equiv.swap 0 1) (pairMap (Equiv.swap 0 1) q) = q := by
              rw [← pairMap_mul]; simp
            exact congrArg Blowup4Vertex.pair hsq
          | sel s => rfl }
    refine SimpleGraph.sameDegreeSequence_of_equiv_ncard e fun v ↦ ?_
    cases v with
    | port i k =>
      change ((blowup4Graph sizeG).neighborSet (.port i k)).ncard =
        ((blowup4Graph sizeH).neighborSet (.port (Equiv.swap 0 1 i) _)).ncard
      rw [ncard_neighborSet_blowup4_port, ncard_neighborSet_blowup4_port]
    | sel s =>
      change ((blowup4Graph sizeG).neighborSet (.sel s)).ncard =
        ((blowup4Graph sizeH).neighborSet (.sel s)).ncard
      rw [ncard_neighborSet_blowup4_sel, ncard_neighborSet_blowup4_sel]
    | pair q =>
      change ((blowup4Graph sizeG).neighborSet (.pair q)).ncard =
        ((blowup4Graph sizeH).neighborSet (.pair (pairMap (Equiv.swap 0 1) q))).ncard
      rw [ncard_neighborSet_blowup4_pair, ncard_neighborSet_blowup4_pair]
      have hswap : ∀ i : Fin 4,
          (if Equiv.swap 0 1 i ∈ (pairMap (Equiv.swap 0 1) q).1 then
            sizeH (Equiv.swap 0 1 i) else 0) =
          if i ∈ q.1 then sizeG i else 0 := fun i ↦ by
        have hmem : Equiv.swap (0 : Fin 4) 1 i ∈ (pairMap (Equiv.swap 0 1) q).1 ↔ i ∈ q.1 := by
          change Equiv.swap 0 1 i ∈ q.1.map (Equiv.swap 0 1) ↔ i ∈ q.1
          rw [Sym2.mem_map]
          exact ⟨fun ⟨j, hj, hij⟩ ↦ ((Equiv.swap 0 1).injective hij) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩
        rw [← sizeG_swap01 i]
        by_cases ha1 : Equiv.swap (0 : Fin 4) 1 i ∈ (pairMap (Equiv.swap 0 1) q).1
        · rw [ite_eq_left ha1, ite_eq_left (hmem.mp ha1)]
        · rw [ite_eq_right ha1, ite_eq_right (fun h ↦ ha1 (hmem.mpr h))]
      have hsum : (∑ i : Fin 4, if i ∈ (pairMap (Equiv.swap 0 1) q).1 then sizeH i else 0) =
          ∑ i : Fin 4, if Equiv.swap 0 1 i ∈ (pairMap (Equiv.swap 0 1) q).1 then
            sizeH (Equiv.swap 0 1 i) else 0 :=
        (Equiv.sum_comp (Equiv.swap (0 : Fin 4) 1)
          (fun j ↦ if j ∈ (pairMap (Equiv.swap 0 1) q).1 then sizeH j else 0)).symm
      rw [hsum]
      simp_rw [hswap]
  exact h1.trans (hmid.trans h2)

private def deletePortSize (a : Fin 4 → ℕ) (i₀ : Fin 4) : Fin 4 → ℕ :=
  fun j ↦ if j = i₀ then a i₀ - 1 else a j

private noncomputable def vertexCardPortIso {a : Fin 4 → ℕ} (i₀ : Fin 4) (k₀ : Fin (a i₀)) :
    (blowup4Graph a).vertexCard (.port i₀ k₀) ≃g blowup4Graph (deletePortSize a i₀) := by
  classical
  have hcast : ∀ j : Fin 4, j ≠ i₀ → a j = deletePortSize a i₀ j := fun j hj ↦ by
    simp [deletePortSize, hj]
  have hcast_eq : a i₀ - 1 = deletePortSize a i₀ i₀ := by simp [deletePortSize]
  have ha_pos : 0 < a i₀ := k₀.pos
  have ha_eq : (a i₀ - 1) + 1 = a i₀ := Nat.sub_add_cancel ha_pos
  let k0' : Fin ((a i₀ - 1) + 1) := Fin.cast ha_eq.symm k₀
  let eCast1 : Fin ((a i₀ - 1) + 1) ≃ Fin (a i₀) :=
    { toFun := Fin.cast ha_eq, invFun := Fin.cast ha_eq.symm
      left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
  let eCast2 : Fin (a i₀ - 1) ≃ Fin (deletePortSize a i₀ i₀) :=
    { toFun := Fin.cast hcast_eq, invFun := Fin.cast hcast_eq.symm
      left_inv := fun _ ↦ Fin.ext rfl, right_inv := fun _ ↦ Fin.ext rfl }
  let eSucc : Fin (a i₀ - 1) ≃ {k : Fin (a i₀) // k ≠ k₀} :=
    (finSuccAboveEquiv k0').trans
      { toFun := fun ⟨x, hx⟩ ↦
          ⟨eCast1 x, fun h ↦ hx (Fin.ext (by simpa [eCast1, k0'] using congrArg Fin.val h))⟩
        invFun := fun ⟨x, hx⟩ ↦
          ⟨eCast1.symm x, fun h ↦ hx (Fin.ext (by simpa [eCast1, k0'] using congrArg Fin.val h))⟩
        left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eCast1.symm_apply_apply _)
        right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eCast1.apply_symm_apply _) }
  let ePort : {k : Fin (a i₀) // k ≠ k₀} ≃ Fin (deletePortSize a i₀ i₀) :=
    (eSucc.symm).trans eCast2
  let toFun : {w : Blowup4Vertex a // w ≠ .port i₀ k₀} → Blowup4Vertex (deletePortSize a i₀)
    | ⟨.port j k, hk⟩ =>
      if hj : j = i₀ then
        let k' : Fin (a i₀) := hj ▸ k
        have hk' : k' ≠ k₀ := fun h ↦ hk (by subst hj; exact congrArg (Blowup4Vertex.port j) h)
        .port i₀ (ePort ⟨k', hk'⟩)
      else .port j (Fin.cast (hcast j hj) k)
    | ⟨.pair q, _⟩ => .pair q
    | ⟨.sel s, _⟩ => .sel s
  let invFun : Blowup4Vertex (deletePortSize a i₀) → {w : Blowup4Vertex a // w ≠ .port i₀ k₀}
    | .port j l =>
      if hj : j = i₀ then
        let p := ePort.symm (hj ▸ l)
        ⟨.port i₀ p.1, fun h ↦ p.2 (Fin.ext (by
          have h2 := (Blowup4Vertex.port.inj h).2
          simpa using congrArg Fin.val (eq_of_heq h2)))⟩
      else ⟨.port j (Fin.cast (hcast j hj).symm l), fun h ↦ by cases h; exact hj rfl⟩
    | .pair q => ⟨.pair q, by simp⟩
    | .sel s => ⟨.sel s, by simp⟩
  refine
    { toFun := toFun, invFun := invFun
      left_inv := fun x ↦ by
        rcases x with ⟨w, hw⟩
        cases w with
        | port j k =>
          dsimp [toFun, invFun]
          by_cases hj : j = i₀
          · subst hj
            change invFun (toFun ⟨.port j k, hw⟩) = _
            have hto : toFun ⟨.port j k, hw⟩ =
                .port j (ePort ⟨k, fun h ↦ hw (congrArg (Blowup4Vertex.port j) h)⟩) := by
              dsimp [toFun]; rw [dite_eq_left rfl]
            rw [hto]
            dsimp [invFun]
            rw [dite_eq_left rfl]
            exact Subtype.ext (congrArg (Blowup4Vertex.port j)
              (congrArg Subtype.val (ePort.symm_apply_apply _)))
          · change invFun (toFun ⟨.port j k, hw⟩) = _
            have hto : toFun ⟨.port j k, hw⟩ = .port j (Fin.cast (hcast j hj) k) := by
              dsimp [toFun]; rw [dite_eq_right hj]
            rw [hto]
            dsimp [invFun]
            rw [dite_eq_right hj]
        | pair q => rfl
        | sel s => rfl
      right_inv := fun w ↦ by
        cases w with
        | port j l =>
          dsimp [toFun, invFun]
          by_cases hj : j = i₀
          · subst hj
            change toFun (invFun (.port j l)) = _
            have hinv : invFun (.port j l) =
                ⟨.port j (ePort.symm l).1,
                  fun h ↦ (ePort.symm l).2 (Fin.ext (by
                    have h2 := (Blowup4Vertex.port.inj h).2
                    simpa using congrArg Fin.val (eq_of_heq h2)))⟩ := by
              dsimp [invFun]; rw [dite_eq_left rfl]
            rw [hinv]
            dsimp [toFun]
            rw [dite_eq_left rfl]
            exact congrArg (Blowup4Vertex.port j) (ePort.apply_symm_apply _)
          · change toFun (invFun (.port j l)) = _
            have hinv : invFun (.port j l) =
                ⟨.port j (Fin.cast (hcast j hj).symm l), fun h ↦ by cases h; exact hj rfl⟩ := by
              dsimp [invFun]; rw [dite_eq_right hj]
            rw [hinv]
            dsimp [toFun]
            rw [dite_eq_right hj]
        | pair q => rfl
        | sel s => rfl
      map_rel_iff' := by
        intro ⟨u, hu⟩ ⟨v, hv⟩
        change blowup4Adj (deletePortSize a i₀) (toFun ⟨u, hu⟩) (toFun ⟨v, hv⟩) ↔ blowup4Adj a u v
        cases u <;> cases v <;> dsimp [toFun]
        · split_ifs <;> simp
        · split_ifs with h1 <;> simp [h1]
        · split_ifs <;> simp
        · split_ifs with h1 <;> simp [h1]
        · simp
        · simp
        · split_ifs <;> simp
        · simp
        · simp }

private noncomputable def mapG (v : Blowup4Vertex sizeG) : Blowup4Vertex sizeH :=
  match v with
  | .port 1 k => .port 0 (Fin.cast rfl k)
  | .port 2 k => .port 2 (Fin.cast rfl k)
  | .port 3 k => .port 3 (Fin.cast rfl k)
  | .port 0 _ => .sel 0
  | .pair _ => .sel 0
  | .sel _ => .sel 0

private noncomputable def vertexCardIsoPort {a b : Fin 4 → ℕ} {i₀ j₀ : Fin 4}
    (k₀ : Fin (a i₀)) (l₀ : Fin (b j₀))
    (ψ : blowup4Graph (deletePortSize a i₀) ≃g blowup4Graph (deletePortSize b j₀)) :
    (blowup4Graph a).vertexCard (.port i₀ k₀) ≃g (blowup4Graph b).vertexCard (.port j₀ l₀) :=
  (vertexCardPortIso i₀ k₀).trans (ψ.trans (vertexCardPortIso j₀ l₀).symm)

private noncomputable def goodPortCardIso :
    ∀ v : Blowup4Vertex sizeG,
      (∃ k, v = .port 1 k) ∨ (∃ k, v = .port 2 k) ∨ (∃ k, v = .port 3 k) →
      (blowup4Graph sizeG).vertexCard v ≃g (blowup4Graph sizeH).vertexCard (mapG v)
  | .port 0 _, h => False.elim (by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
  | .port 1 k, _ =>
    have h1 : ∀ i, deletePortSize sizeG 1 i = deletePortSize sizeH 0 ((1 : Equiv.Perm (Fin 4)) i) :=
      by decide
    vertexCardIsoPort (a := sizeG) (b := sizeH) (i₀ := 1) (j₀ := 0) k (Fin.cast rfl k)
      (blowup4IsoOfPerm (τ := 1) Equiv.Perm.sign_one h1)
  | .port 2 k, _ =>
    let τ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2
    have hτ : Equiv.Perm.sign τ = 1 := by decide
    have h2 : ∀ i, deletePortSize sizeG 2 i = deletePortSize sizeH 2 (τ i) := by decide
    vertexCardIsoPort (a := sizeG) (b := sizeH) (i₀ := 2) (j₀ := 2) k (Fin.cast rfl k)
      (blowup4IsoOfPerm hτ h2)
  | .port 3 k, _ =>
    let τ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3
    have hτ : Equiv.Perm.sign τ = 1 := by decide
    have h3 : ∀ i, deletePortSize sizeG 3 i = deletePortSize sizeH 3 (τ i) := by decide
    vertexCardIsoPort (a := sizeG) (b := sizeH) (i₀ := 3) (j₀ := 3) k (Fin.cast rfl k)
      (blowup4IsoOfPerm hτ h3)
  | .pair _, h => False.elim (by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)
  | .sel _, h => False.elim (by rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h)

private def isGoodPortG : Blowup4Vertex sizeG → Bool
  | .port 1 _ | .port 2 _ | .port 3 _ => true
  | _ => false

private def goodPortFinsetG : Finset (Blowup4Vertex sizeG) :=
  Finset.univ.filter (fun v ↦ isGoodPortG v = true)

private lemma mem_goodPortFinsetG_iff (v : Blowup4Vertex sizeG) :
    v ∈ goodPortFinsetG ↔
      (∃ k, v = .port 1 k) ∨ (∃ k, v = .port 2 k) ∨ (∃ k, v = .port 3 k) := by
  dsimp [goodPortFinsetG]; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  cases v with
  | port i k =>
    fin_cases i
    · simp [isGoodPortG]
    · exact ⟨fun _ ↦ Or.inl ⟨k, rfl⟩, fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inl ⟨k, rfl⟩), fun _ ↦ rfl⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr ⟨k, rfl⟩), fun _ ↦ rfl⟩
  | pair _ => simp [isGoodPortG]
  | sel _ => simp [isGoodPortG]

private lemma disjoint_univ_image_of_disjoint {α β γ : Type*} [Fintype α] [Fintype β]
    [DecidableEq γ] (f1 : α → γ) (f2 : β → γ) (hdisj : ∀ a b, f1 a ≠ f2 b) :
    Disjoint (Finset.univ.image f1) (Finset.univ.image f2) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rcases Finset.mem_image.mp hv1 with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hv2 with ⟨b, _, h⟩
  exact hdisj a b h.symm

private lemma card_goodPortFinsetG : goodPortFinsetG.card = 51 := by
  let S1 : Finset (Blowup4Vertex sizeG) := Finset.univ.image (.port 1)
  let S2 : Finset (Blowup4Vertex sizeG) := Finset.univ.image (.port 2)
  let S3 : Finset (Blowup4Vertex sizeG) := Finset.univ.image (.port 3)
  have heq : goodPortFinsetG = S1 ∪ S2 ∪ S3 := by
    ext v; rw [mem_goodPortFinsetG_iff]
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, S1, S2, S3]
    constructor
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact Or.inl (Or.inl ⟨k, rfl⟩)
      · exact Or.inl (Or.inr ⟨k, rfl⟩)
      · exact Or.inr ⟨k, rfl⟩
    · rintro ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨k, rfl⟩)
      · exact Or.inl ⟨k, rfl⟩
      · exact Or.inr (Or.inl ⟨k, rfl⟩)
      · exact Or.inr (Or.inr ⟨k, rfl⟩)
  have h12 := disjoint_univ_image_of_disjoint (Blowup4Vertex.port (a := sizeG) 1)
    (Blowup4Vertex.port (a := sizeG) 2) (fun _ _ h ↦ by cases h)
  have h123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro v hv12 hv3
    rcases Finset.mem_image.mp hv3 with ⟨_, _, rfl⟩
    rcases Finset.mem_union.mp hv12 with hv1 | hv2
    · rcases Finset.mem_image.mp hv1 with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_image.mp hv2 with ⟨_, _, h⟩; cases h
  rw [heq, Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  decide

/-- **Theorem (`thm:78`)**: `graph78G` and `graph78H` share at least `51` common cards. -/
theorem graph78_deckOverlap_ge : 51 ≤ graph78G.deckOverlap graph78H := by
  let S : Finset (Fin 78) := goodPortFinsetG.map equiv78G.symm.toEmbedding
  have hS : S.card = 51 := by rw [Finset.card_map, card_goodPortFinsetG]
  rw [← hS]
  let ι : Fin 78 → Fin 78 := fun x ↦ equiv78H.symm (mapG (equiv78G x))
  refine SimpleGraph.le_deckOverlap_of_injOn (G := graph78G) (H := graph78H) (S := S) (ι := ι)
    ?_ ?_
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding, S] at hx hy
    rcases hx with ⟨vx, hvx, rfl⟩; rcases hy with ⟨vy, hvy, rfl⟩
    have hmap : mapG vx = mapG vy := equiv78H.symm.injective (by simpa [ι] using hxy)
    rw [mem_goodPortFinsetG_iff] at hvx hvy
    rcases hvx with ⟨kx, rfl⟩ | ⟨kx, rfl⟩ | ⟨kx, rfl⟩ <;>
      rcases hvy with ⟨ky, rfl⟩ | ⟨ky, rfl⟩ | ⟨ky, rfl⟩
    · simp only [mapG, Blowup4Vertex.port.injEq, heq_eq_eq, true_and] at hmap
      have hkx : kx = ky := Fin.ext (congrArg Fin.val hmap); subst hkx; rfl
    · simp only [mapG, Blowup4Vertex.port.injEq] at hmap; cases hmap.1
    · simp only [mapG, Blowup4Vertex.port.injEq] at hmap; cases hmap.1
    · simp only [mapG, Blowup4Vertex.port.injEq] at hmap; cases hmap.1
    · simp only [mapG, Blowup4Vertex.port.injEq, heq_eq_eq, true_and] at hmap
      have hkx : kx = ky := Fin.ext (congrArg Fin.val hmap); subst hkx; rfl
    · simp only [mapG, Blowup4Vertex.port.injEq] at hmap; cases hmap.1
    · simp only [mapG, Blowup4Vertex.port.injEq] at hmap; cases hmap.1
    · simp only [mapG, Blowup4Vertex.port.injEq] at hmap; cases hmap.1
    · simp only [mapG, Blowup4Vertex.port.injEq, heq_eq_eq, true_and] at hmap
      have hkx : kx = ky := Fin.ext (congrArg Fin.val hmap); subst hkx; rfl
  · intro x hx
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, S] at hx
    rcases hx with ⟨v, hv, rfl⟩
    rw [mem_goodPortFinsetG_iff] at hv
    let ψ := goodPortCardIso v hv
    have e1 : graph78G.vertexCard (equiv78G.symm v) ≃g (blowup4Graph sizeG).vertexCard v := by
      have h := graph78GIso.vertexCard (equiv78G.symm v)
      have happly : graph78GIso (equiv78G.symm v) = v := equiv78G.apply_symm_apply v
      rw [happly] at h; exact h
    have e2 : (blowup4Graph sizeH).vertexCard (mapG v) ≃g
        graph78H.vertexCard (ι (equiv78G.symm v)) := by
      have h := graph78HIso.symm.vertexCard (mapG v)
      have happly : graph78HIso.symm (mapG v) = ι (equiv78G.symm v) := by
        change equiv78H.symm (mapG v) = equiv78H.symm (mapG (equiv78G (equiv78G.symm v)))
        rw [equiv78G.apply_symm_apply]
      rw [happly] at h; exact h
    exact ⟨e1.trans (ψ.trans e2)⟩

/-- **Theorem (`thm:78`)**: The common-card overlap of `graph78G` and `graph78H` strictly exceeds
`bbfQ 78 = 50`. -/
theorem graph78_deckOverlap_gt_bbfQ : bbfQ 78 < graph78G.deckOverlap graph78H := by
  rw [bbfQ_78]; exact Nat.lt_of_lt_of_le (by decide) graph78_deckOverlap_ge

/-- **Theorem (`thm:78`)**: There exist connected, nonisomorphic `78`-vertex graphs `G, H` with the
same degree sequence and common-card overlap `b(G, H) ≥ 51 > 50 = Q(78)`. -/
theorem thm_78 :
    ∃ G H : SimpleGraph (Fin 78),
      G.Connected ∧ H.Connected ∧ IsEmpty (G ≃g H) ∧
        SimpleGraph.SameDegreeSequence G H ∧
        51 ≤ G.deckOverlap H ∧ bbfQ 78 < G.deckOverlap H :=
  ⟨graph78G, graph78H, graph78G_connected, graph78H_connected, graph78_not_iso,
    graph78_sameDegreeSequence, graph78_deckOverlap_ge, graph78_deckOverlap_gt_bbfQ⟩

/-! ### Exact Deck Overlap `51` (`tab:checks` row 1) -/

private lemma count_deg_le3_card_generic {a : Fin 4 → ℕ} (ha : ∀ i, 14 ≤ a i)
    (v₀ : Blowup4Vertex a) :
    (Finset.univ.filter fun u : {w : Blowup4Vertex a // w ≠ v₀} ↦
      (((blowup4Graph a).vertexCard v₀).neighborSet u).ncard ≤ 3).card =
        match v₀ with
        | .port _ _ => (∑ i : Fin 4, a i) - 1
        | .pair _ => ∑ i : Fin 4, a i
        | .sel _ => ∑ i : Fin 4, a i := by
  have h1 : ∀ u : {w : Blowup4Vertex a // w ≠ v₀},
      (((blowup4Graph a).vertexCard v₀).neighborSet u).ncard ≤ 3 ↔
        ∃ i k, u.1 = .port i k := by
    intro u; rw [ncard_neighborSet_vertexCard_lt_of_ne]
    cases hu : u.1 with
    | port i k =>
      have h3 : ((blowup4Graph a).neighborSet (.port i k)).ncard = 3 :=
        ncard_neighborSet_blowup4_port a i k
      rw [h3]; split_ifs <;> exact ⟨fun _ ↦ ⟨i, k, rfl⟩, fun _ ↦ by omega⟩
    | pair q =>
      have h31 : 31 ≤ ((blowup4Graph a).neighborSet (.pair q)).ncard :=
        thirty_one_le_ncard_blowup4_pair ha q
      split_ifs
      · exact ⟨fun h ↦ by omega, fun ⟨_, _, hk⟩ ↦ by cases hk⟩
      · exact ⟨fun h ↦ by omega, fun ⟨_, _, hk⟩ ↦ by cases hk⟩
    | sel s =>
      have h8 : ((blowup4Graph a).neighborSet (.sel s)).ncard = 8 :=
        ncard_neighborSet_blowup4_sel a s
      rw [h8]; split_ifs <;> exact ⟨fun h ↦ by omega, fun ⟨_, _, hk⟩ ↦ by cases hk⟩
  have hcard_eq : (Finset.univ.filter fun u : {w : Blowup4Vertex a // w ≠ v₀} ↦
      (((blowup4Graph a).vertexCard v₀).neighborSet u).ncard ≤ 3).card =
      Fintype.card {u : {w : Blowup4Vertex a // w ≠ v₀} // ∃ i k, u.1 = .port i k} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun ⟨u, hu⟩ ↦ ⟨u, (h1 u).mp (Finset.mem_filter.mp hu).2⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h1 u).mpr hu⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [hcard_eq]
  cases v₀ with
  | port i₀ k₀ =>
    have ePort : {u : {w : Blowup4Vertex a // w ≠ .port i₀ k₀} // ∃ i k, u.1 = .port i k} ≃
        {p : Σ i : Fin 4, Fin (a i) // p ≠ ⟨i₀, k₀⟩} :=
      { toFun := fun ⟨⟨w, hw⟩, h⟩ ↦ match w, hw, h with
          | .port i k, hw, _ => ⟨⟨i, k⟩, fun heq ↦ hw (by cases heq; rfl)⟩
          | .pair _, _, h => False.elim (by rcases h with ⟨_, _, h⟩; cases h)
          | .sel _, _, h => False.elim (by rcases h with ⟨_, _, h⟩; cases h)
        invFun := fun ⟨⟨i, k⟩, hk⟩ ↦
          ⟨⟨.port i k, fun heq ↦ hk (by cases heq; rfl)⟩, ⟨i, k, rfl⟩⟩
        left_inv := fun ⟨⟨w, _⟩, h⟩ ↦ by
          cases w with
          | port _ _ => rfl
          | pair _ => exfalso; rcases h with ⟨_, _, h⟩; cases h
          | sel _ => exfalso; rcases h with ⟨_, _, h⟩; cases h
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    rw [Fintype.card_congr ePort]
    have hsub := SimpleGraph.card_subtype_ne_eq (V := Σ i : Fin 4, Fin (a i)) ⟨i₀, k₀⟩
    rw [Fintype.card_sigma] at hsub
    simp [Fintype.card_fin] at hsub ⊢
  | pair q₀ =>
    have ePort : {u : {w : Blowup4Vertex a // w ≠ .pair q₀} // ∃ i k, u.1 = .port i k} ≃
        Σ i : Fin 4, Fin (a i) :=
      { toFun := fun ⟨⟨w, hw⟩, h⟩ ↦ match w, hw, h with
          | .port i k, _, _ => ⟨i, k⟩
          | .pair _, _, h => False.elim (by rcases h with ⟨_, _, h⟩; cases h)
          | .sel _, _, h => False.elim (by rcases h with ⟨_, _, h⟩; cases h)
        invFun := fun ⟨i, k⟩ ↦ ⟨⟨.port i k, by simp⟩, ⟨i, k, rfl⟩⟩
        left_inv := fun ⟨⟨w, _⟩, h⟩ ↦ by
          cases w with
          | port _ _ => rfl
          | pair _ => exfalso; rcases h with ⟨_, _, h⟩; cases h
          | sel _ => exfalso; rcases h with ⟨_, _, h⟩; cases h
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr ePort, Fintype.card_sigma]; simp
  | sel s₀ =>
    have ePort : {u : {w : Blowup4Vertex a // w ≠ .sel s₀} // ∃ i k, u.1 = .port i k} ≃
        Σ i : Fin 4, Fin (a i) :=
      { toFun := fun ⟨⟨w, hw⟩, h⟩ ↦ match w, hw, h with
          | .port i k, _, _ => ⟨i, k⟩
          | .pair _, _, h => False.elim (by rcases h with ⟨_, _, h⟩; cases h)
          | .sel _, _, h => False.elim (by rcases h with ⟨_, _, h⟩; cases h)
        invFun := fun ⟨i, k⟩ ↦ ⟨⟨.port i k, by simp⟩, ⟨i, k, rfl⟩⟩
        left_inv := fun ⟨⟨w, _⟩, h⟩ ↦ by
          cases w with
          | port _ _ => rfl
          | pair _ => exfalso; rcases h with ⟨_, _, h⟩; cases h
          | sel _ => exfalso; rcases h with ⟨_, _, h⟩; cases h
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr ePort, Fintype.card_sigma]; simp

private lemma ncard_neighborSet_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (v : V) : (H.neighborSet (φ v)).ncard = (G.neighborSet v).ncard := by
  rw [← φ.image_neighborSet, Set.ncard_image_of_injective _ φ.injective]

private lemma count_deg_le_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (d : ℕ) :
    (Finset.univ.filter fun u : V ↦ (G.neighborSet u).ncard ≤ d).card =
      (Finset.univ.filter fun w : W ↦ (H.neighborSet w).ncard ≤ d).card := by
  classical
  let e : {u : V // (G.neighborSet u).ncard ≤ d} ≃ {w : W // (H.neighborSet w).ncard ≤ d} :=
    { toFun := fun u ↦ ⟨φ u.1, by rw [ncard_neighborSet_eq_of_iso φ]; exact u.2⟩
      invFun := fun w ↦ ⟨φ.symm w.1, by rw [ncard_neighborSet_eq_of_iso φ.symm]; exact w.2⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.1)
      right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1) }
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  let e1 : (Finset.univ.filter fun u : V ↦ (G.neighborSet u).ncard ≤ d) ≃
      {u : V // (G.neighborSet u).ncard ≤ d} :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨u, (Finset.mem_filter.mp hu).2⟩
      invFun := fun ⟨u, hu⟩ ↦ ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e2 : (Finset.univ.filter fun w : W ↦ (H.neighborSet w).ncard ≤ d) ≃
      {w : W // (H.neighborSet w).ncard ≤ d} :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact Fintype.card_congr (e1.trans (e.trans e2.symm))

private lemma exists_sel_notMem_pair (q : Pair4) : ∃ s : Fin 6, q.1 ∉ selEdges s := by
  revert q; decide

private noncomputable def vertexCardIsoToInduce {a b : Fin 4 → ℕ} {v₀ : Blowup4Vertex a}
    {w₀ : Blowup4Vertex b} (φ : (blowup4Graph a).vertexCard v₀ ≃g (blowup4Graph b).vertexCard w₀) :
    (blowup4Graph a).induce {u | some u ≠ some v₀} ≃g
      (blowup4Graph b).induce {w | some w ≠ some w₀} :=
  let eA : {u : Blowup4Vertex a // some u ≠ some v₀} ≃ {u : Blowup4Vertex a // u ≠ v₀} :=
    { toFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (congrArg some h)⟩
      invFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (Option.some.inj h)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eB : {w : Blowup4Vertex b // w ≠ w₀} ≃ {w : Blowup4Vertex b // some w ≠ some w₀} :=
    { toFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (Option.some.inj h)⟩
      invFun := fun x ↦ ⟨x.1, fun h ↦ x.2 (congrArg some h)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  ({ toEquiv := eA, map_rel_iff' := by intro x y; rfl } :
      (blowup4Graph a).induce {u | some u ≠ some v₀} ≃g (blowup4Graph a).vertexCard v₀).trans
    (φ.trans { toEquiv := eB, map_rel_iff' := by intro x y; rfl })

private lemma bad_vertex_no_iso_card (v : Blowup4Vertex sizeG) (hv : v ∉ goodPortFinsetG)
    (w : Blowup4Vertex sizeH) :
    IsEmpty ((blowup4Graph sizeG).vertexCard v ≃g (blowup4Graph sizeH).vertexCard w) := by
  refine ⟨fun φ ↦ ?_⟩
  have ha14 : ∀ i, 14 ≤ sizeG i := fun i ↦ by fin_cases i <;> decide
  have hb14 : ∀ i, 14 ≤ sizeH i := fun i ↦ by fin_cases i <;> decide
  have hsumG : ∑ i : Fin 4, sizeG i = 66 := by decide
  have hsumH : ∑ i : Fin 4, sizeH i = 66 := by decide
  cases v with
  | port i k =>
    have hi0 : i = 0 := by
      fin_cases i
      · rfl
      · exfalso; exact hv ((mem_goodPortFinsetG_iff _).mpr (Or.inl ⟨k, rfl⟩))
      · exfalso; exact hv ((mem_goodPortFinsetG_iff _).mpr (Or.inr (Or.inl ⟨k, rfl⟩)))
      · exfalso; exact hv ((mem_goodPortFinsetG_iff _).mpr (Or.inr (Or.inr ⟨k, rfl⟩)))
    subst hi0
    cases w with
    | port j l =>
      have hiso : Nonempty (blowup4Graph (deletePortSize sizeG 0) ≃g
          blowup4Graph (deletePortSize sizeH j)) :=
        ⟨(vertexCardPortIso 0 k).symm.trans (φ.trans (vertexCardPortIso j l))⟩
      have ha' : ∀ x, 14 ≤ deletePortSize sizeG 0 x := fun x ↦ by fin_cases x <;> decide
      have hb' : ∀ x, 14 ≤ deletePortSize sizeH j x := fun x ↦ by
        fin_cases j <;> fin_cases x <;> decide
      obtain ⟨τ, hτ, hsizes⟩ := (blowup4_iso_iff ha' hb').mp hiso
      have h0 := hsizes 0
      fin_cases j
      · have : ∀ x : Fin 4, deletePortSize sizeG 0 0 ≠ deletePortSize sizeH 0 x := by decide
        exact this (τ 0) h0
      · have hswap : τ = Equiv.swap 0 1 :=
          perm_swap01_of_sizes hsizes
            (by decide : ∀ i x : Fin 4,
              deletePortSize sizeG 0 i = deletePortSize sizeH 1 x → x = Equiv.swap 0 1 i)
        rw [hswap, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)] at hτ
        cases hτ
      · have : ∀ x : Fin 4, deletePortSize sizeG 0 0 ≠ deletePortSize sizeH 2 x := by decide
        exact this (τ 0) h0
      · have : ∀ x : Fin 4, deletePortSize sizeG 0 0 ≠ deletePortSize sizeH 3 x := by decide
        exact this (τ 0) h0
    | pair q' =>
      have hc := count_deg_le_of_iso φ 3
      rw [count_deg_le3_card_generic ha14 (.port 0 k),
        count_deg_le3_card_generic hb14 (.pair q'), hsumG, hsumH] at hc
      dsimp only at hc; omega
    | sel s' =>
      have hc := count_deg_le_of_iso φ 3
      rw [count_deg_le3_card_generic ha14 (.port 0 k),
        count_deg_le3_card_generic hb14 (.sel s'), hsumG, hsumH] at hc
      dsimp only at hc; omega
  | pair q =>
    cases w with
    | port j l =>
      have hc := count_deg_le_of_iso φ 3
      rw [count_deg_le3_card_generic ha14 (.pair q),
        count_deg_le3_card_generic hb14 (.port j l), hsumG, hsumH] at hc
      dsimp only at hc; omega
    | pair q' =>
      obtain ⟨τ, hτ, hsizes⟩ := blowup4_iso_parity_core ha14 hb14 (some (.pair q)) (some (.pair q'))
        (Or.inr (Or.inl ⟨q, q', rfl, rfl⟩)) (vertexCardIsoToInduce φ)
      have hswap : τ = Equiv.swap 0 1 :=
        perm_swap01_of_sizes hsizes
          (by decide : ∀ i j : Fin 4, sizeG i = sizeH j → j = Equiv.swap 0 1 i)
      rw [hswap, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)] at hτ
      cases hτ
    | sel s' =>
      obtain ⟨s₀, hs₀⟩ := exists_sel_notMem_pair q
      have hd8 : (((blowup4Graph sizeH).vertexCard (.sel s')).neighborSet
          (φ ⟨.sel s₀, by simp⟩)).ncard = 8 := by
        rw [ncard_neighborSet_eq_of_iso φ, ncard_neighborSet_vertexCard_lt_of_ne]
        have hnadj : ¬ (blowup4Graph sizeG).Adj (.sel s₀) (.pair q) := by
          rw [blowup4Graph_adj_sel_pair]; exact hs₀
        rw [ite_eq_right hnadj, ncard_neighborSet_blowup4_sel]
      rcases hu : φ ⟨.sel s₀, by simp⟩ with ⟨u, hu'⟩
      rw [hu, ncard_neighborSet_vertexCard_lt_of_ne] at hd8
      cases hu'u : u with
      | port i₁ k₁ =>
        have h3 : ((blowup4Graph sizeH).neighborSet u).ncard = 3 := by
          rw [hu'u, ncard_neighborSet_blowup4_port]
        rw [h3] at hd8; split_ifs at hd8 <;> omega
      | pair q₁ =>
        have h31 : 31 ≤ ((blowup4Graph sizeH).neighborSet (.pair q₁)).ncard :=
          thirty_one_le_ncard_blowup4_pair hb14 q₁
        dsimp only at hd8
        change (if (blowup4Graph sizeH).Adj u (.sel s') then
            ((blowup4Graph sizeH).neighborSet u).ncard - 1
          else ((blowup4Graph sizeH).neighborSet u).ncard) = 8 at hd8
        rw [hu'u] at hd8; split_ifs at hd8 <;> omega
      | sel s₁ =>
        have hadj : (blowup4Graph sizeH).Adj u (.sel s') := by
          rw [hu'u, blowup4Graph_adj_sel_sel]; intro h; exact hu' (by rw [hu'u, h])
        have h8 : ((blowup4Graph sizeH).neighborSet u).ncard = 8 := by
          rw [hu'u, ncard_neighborSet_blowup4_sel]
        rw [ite_eq_left hadj, h8] at hd8; omega
  | sel s =>
    cases w with
    | port j l =>
      have hc := count_deg_le_of_iso φ 3
      rw [count_deg_le3_card_generic ha14 (.sel s),
        count_deg_le3_card_generic hb14 (.port j l), hsumG, hsumH] at hc
      dsimp only at hc; omega
    | pair q' =>
      obtain ⟨s₀', hs₀'⟩ := exists_sel_notMem_pair q'
      have hd8 : (((blowup4Graph sizeG).vertexCard (.sel s)).neighborSet
          (φ.symm ⟨.sel s₀', by simp⟩)).ncard = 8 := by
        rw [ncard_neighborSet_eq_of_iso φ.symm, ncard_neighborSet_vertexCard_lt_of_ne]
        have hnadj : ¬ (blowup4Graph sizeH).Adj (.sel s₀') (.pair q') := by
          rw [blowup4Graph_adj_sel_pair]; exact hs₀'
        rw [ite_eq_right hnadj, ncard_neighborSet_blowup4_sel]
      rcases hu : φ.symm ⟨.sel s₀', by simp⟩ with ⟨u, hu'⟩
      rw [hu, ncard_neighborSet_vertexCard_lt_of_ne] at hd8
      cases hu'u : u with
      | port i₁ k₁ =>
        have h3 : ((blowup4Graph sizeG).neighborSet u).ncard = 3 := by
          rw [hu'u, ncard_neighborSet_blowup4_port]
        rw [h3] at hd8; split_ifs at hd8 <;> omega
      | pair q₁ =>
        have h31 : 31 ≤ ((blowup4Graph sizeG).neighborSet (.pair q₁)).ncard :=
          thirty_one_le_ncard_blowup4_pair ha14 q₁
        dsimp only at hd8
        change (if (blowup4Graph sizeG).Adj u (.sel s) then
            ((blowup4Graph sizeG).neighborSet u).ncard - 1
          else ((blowup4Graph sizeG).neighborSet u).ncard) = 8 at hd8
        rw [hu'u] at hd8; split_ifs at hd8 <;> omega
      | sel s₁ =>
        have hadj : (blowup4Graph sizeG).Adj u (.sel s) := by
          rw [hu'u, blowup4Graph_adj_sel_sel]; intro h; exact hu' (by rw [hu'u, h])
        have h8 : ((blowup4Graph sizeG).neighborSet u).ncard = 8 := by
          rw [hu'u, ncard_neighborSet_blowup4_sel]
        rw [ite_eq_left hadj, h8] at hd8; omega
    | sel s' =>
      obtain ⟨τ, hτ, hsizes⟩ := blowup4_iso_parity_core ha14 hb14 (some (.sel s)) (some (.sel s'))
        (Or.inr (Or.inr ⟨s, s', rfl, rfl⟩)) (vertexCardIsoToInduce φ)
      have hswap : τ = Equiv.swap 0 1 :=
        perm_swap01_of_sizes hsizes
          (by decide : ∀ i j : Fin 4, sizeG i = sizeH j → j = Equiv.swap 0 1 i)
      rw [hswap, Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)] at hτ
      cases hτ

/-- **Verification table (`tab:checks`, row 1)**: The exact common-card overlap
`b(graph78G, graph78H)` equals `51` (no pair or selector deletion yields an additional common
card). -/
theorem graph78_deckOverlap_eq : graph78G.deckOverlap graph78H = 51 := by
  classical
  refine le_antisymm ?_ graph78_deckOverlap_ge
  let goodG : Finset (Fin 78) := goodPortFinsetG.map equiv78G.symm.toEmbedding
  let badG : Finset (Fin 78) := Finset.univ \ goodG
  have hdisj : Disjoint goodG badG := disjoint_sdiff_self_right
  have huniv : goodG ∪ badG = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hval : (Finset.univ : Finset (Fin 78)).val = goodG.val + badG.val := by
    rw [← huniv, ← Finset.disjUnion_eq_union goodG badG hdisj, Finset.disjUnion_val]
  have hdeck_split : graph78G.vertexDeck =
      goodG.val.map graph78G.unlabeledCard + badG.val.map graph78G.unlabeledCard := by
    rw [SimpleGraph.vertexDeck_def, hval, Multiset.map_add]
  have hbad_notMem : ∀ c ∈ badG.val.map graph78G.unlabeledCard, c ∉ graph78H.vertexDeck := by
    intro c hc hH
    rcases Multiset.mem_map.mp hc with ⟨x, hx, rfl⟩
    rw [SimpleGraph.vertexDeck_def] at hH
    rcases Multiset.mem_map.mp hH with ⟨y, _, hy⟩
    have hiso : Nonempty (graph78G.vertexCard x ≃g graph78H.vertexCard y) :=
      (SimpleGraph.unlabeledCard_eq_iff graph78G graph78H x y).mp hy.symm
    obtain ⟨ψ⟩ := hiso
    have hnot : equiv78G x ∉ goodPortFinsetG := by
      intro hmem
      have hx' : x ∈ goodG := Finset.mem_map.mpr ⟨equiv78G x, hmem, by simp⟩
      have hx_bad : x ∈ badG := hx
      exact (Finset.mem_sdiff.mp hx_bad).2 hx'
    have hne := bad_vertex_no_iso_card (equiv78G x) hnot (equiv78H y)
    have e1 : (blowup4Graph sizeG).vertexCard (equiv78G x) ≃g graph78G.vertexCard x := by
      have h := graph78GIso.symm.vertexCard (equiv78G x)
      have happly : graph78GIso.symm (equiv78G x) = x := equiv78G.symm_apply_apply x
      rw [happly] at h; exact h
    have e2 : graph78H.vertexCard y ≃g (blowup4Graph sizeH).vertexCard (equiv78H y) :=
      graph78HIso.vertexCard y
    exact hne.false (e1.trans (ψ.trans e2))
  have hle_multi : graph78G.vertexDeck ∩ graph78H.vertexDeck ≤
      goodG.val.map graph78G.unlabeledCard := by
    rw [hdeck_split, Multiset.le_iff_count]
    intro c
    rw [Multiset.count_inter, Multiset.count_add]
    by_cases hc : c ∈ graph78H.vertexDeck
    · have hzero : Multiset.count c (badG.val.map graph78G.unlabeledCard) = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦ hbad_notMem c hmem hc
      rw [hzero, add_zero]
      exact min_le_left _ _
    · have hzero : Multiset.count c graph78H.vertexDeck = 0 := Multiset.count_eq_zero.mpr hc
      rw [hzero]; simp
  rw [SimpleGraph.deckOverlap_def]
  calc (graph78G.vertexDeck ∩ graph78H.vertexDeck).card
      ≤ (goodG.val.map graph78G.unlabeledCard).card := Multiset.card_le_card hle_multi
    _ = goodG.card := by simp
    _ = 51 := by rw [Finset.card_map, card_goodPortFinsetG]

end Papers.arxiv_2608_11930
