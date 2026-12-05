module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean Cardinal, Rose McCarty, Yelena
   Yuditsky, "Biclique decompositions from Welzl orders", arXiv:2606.09785,
   https://arxiv.org/abs/2606.09785. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2606_09785.Defs

/-!
# Graph States, Stabilizer Circuits, and Local Complementation

This module formalizes the quantum-circuit foundations and local-complementation lemma from
Section 3.3 of Cardinal, McCarty, and Yuditsky, *"Biclique decompositions from Welzl orders"*
(`arXiv:2606.09785`), built on `CslibFrontier.Computability.Circuit.Quantum.Basic`.

## Main definitions

* `Papers.«arxiv-2606.09785».phaseGate`, `Papers.«arxiv-2606.09785».czGate`,
  `Papers.«arxiv-2606.09785».stabilizerBasis`, `Papers.«arxiv-2606.09785».IsStabilizerCircuit`:
  the stabilizer gate set `{H, S, CZ}` (`main.tex:600-615`).
* `Papers.«arxiv-2606.09785».inducedEdgeCount`, `Papers.«arxiv-2606.09785».graphState`:
  the `n`-qubit graph state `|G⟩ = 2^{-n/2} ∑_{s ∈ {0,1}^n} (-1)^{|E(G_s)|} |s⟩`
  (`main.tex:596-598`).
* `Papers.«arxiv-2606.09785».toggleEdge`, `Papers.«arxiv-2606.09785».localComplement`:
  single-edge toggling and local complementation `G * v` (`main.tex:630-636`).

## Main results

* `Papers.«arxiv-2606.09785».eval_czPlaced_graphState`,
  `Papers.«arxiv-2606.09785».run_allHadamardCircuit`: preparing `|⊥⟩` via `n` Hadamard gates and
  toggling edges via `CZ` gates (`main.tex:630`).
* `Papers.«arxiv-2606.09785».localComplStabilizer_literal_counterexample`: counterexample on `K_2`
  showing that the literal `H S H` gate sequence in `lem:localComplStabilizer` (`main.tex:639`)
  does not produce `c • |K_2 * 0⟩` for any `c : ℂ`.
* `Papers.«arxiv-2606.09785».localComplement_stabilizerCircuit`: sharp repair of **Lemma
  `lem:localComplStabilizer`** (`main.tex:637-640`), constructing `|G * v⟩` from `|G⟩` with exact
  phase `+1` using `5 + deg_G(v)` stabilizer gates (`H S^3 H` on `v` and `S` on each neighbor).
-/

namespace Papers.arxiv_2606_09785

open Cslib.Quantum

public section

section GraphStates

/-! ### 1. Stabilizer Gate Basis `{H, S, CZ}` and Placed-Gate Actions -/

/-- Build a diagonal `k`-qubit unitary gate from unit-modulus diagonal entries `d`. -/
private noncomputable def diagGate {k : ℕ} (d : (Fin k → Bool) → ℂ)
    (hd : ∀ b, d b * star (d b) = 1) : Gate k :=
  ⟨Matrix.diagonal d, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : y = x
    · subst h
      rw [Finset.sum_eq_single y]
      · simpa using hd y
      · intro z _ hzy; simp [hzy.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hzy : y = z
      · subst hzy; simp [Ne.symm h]
      · simp [hzy]⟩

/-- The single-qubit phase gate `S = diag(1, i)` (`main.tex:606-609`). -/
noncomputable def phaseGate : Gate 1 :=
  diagGate (fun b ↦ if b 0 then Complex.I else 1) fun b ↦ by
    cases b 0 <;> simp

/-- The two-qubit controlled-`Z` gate `CZ = diag(1, 1, 1, -1)` (`main.tex:609-614`). -/
noncomputable def czGate : Gate 2 :=
  diagGate (fun b ↦ if b 0 && b 1 then -1 else 1) fun b ↦ by
    cases b 0 <;> cases b 1 <;> simp

/-- The stabilizer gate basis `{H, S, CZ}` (`main.tex:600-615`). -/
noncomputable def stabilizerBasis : Set (Σ k, Gate k) :=
  {⟨1, Gate.hadamard⟩, ⟨1, phaseGate⟩, ⟨2, czGate⟩}

/-- A quantum circuit is a stabilizer circuit if every gate lies in `{H, S, CZ}`
(`main.tex:600`). -/
def IsStabilizerCircuit {n : ℕ} (C : Circuit n) : Prop :=
  Circuit.IsOver stabilizerBasis C

theorem isStabilizerCircuit_nil {n : ℕ} : IsStabilizerCircuit ([] : Circuit n) :=
  fun _ h ↦ nomatch h

theorem isStabilizerCircuit_append {n : ℕ} {C D : Circuit n}
    (hC : IsStabilizerCircuit C) (hD : IsStabilizerCircuit D) :
    IsStabilizerCircuit (C ++ D) := fun g hg ↦ by
  rcases List.mem_append.mp hg with h | h
  · exact hC g h
  · exact hD g h

theorem isStabilizerCircuit_cons {n : ℕ} {g : PlacedGate n} {C : Circuit n}
    (hg : (⟨g.arity, g.gate⟩ : Σ k, Gate k) ∈ stabilizerBasis) (hC : IsStabilizerCircuit C) :
    IsStabilizerCircuit (g :: C) := fun g' hg' ↦ by
  rcases List.mem_cons.mp hg' with rfl | h
  · exact hg
  · exact hC g' h

/-- Single-wire embedding selecting qubit `u`. -/
def wire1 {n : ℕ} (u : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ u, fun a b _ ↦ Subsingleton.elim a b⟩

private lemma wire1_apply {n : ℕ} (u : Fin n) (i : Fin 1) : wire1 u i = u := rfl

/-- Two-wire embedding selecting distinct qubits `u` and `v`. -/
def wire2 {n : ℕ} (u v : Fin n) (huv : u ≠ v) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then u else v, fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab huv
    · exact absurd hab.symm huv
    · rfl⟩

private lemma wire2_zero {n : ℕ} (u v : Fin n) (huv : u ≠ v) : wire2 u v huv 0 = u := rfl

private lemma wire2_one {n : ℕ} (u v : Fin n) (huv : u ≠ v) : wire2 u v huv 1 = v := rfl

/-- Hadamard gate `H` placed on qubit `u`. -/
noncomputable def hPlaced {n : ℕ} (u : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, wire1 u⟩

/-- Phase gate `S` placed on qubit `u`. -/
noncomputable def sPlaced {n : ℕ} (u : Fin n) : PlacedGate n :=
  ⟨1, phaseGate, wire1 u⟩

/-- Controlled-`Z` gate `CZ` placed on distinct qubits `u` and `v`. -/
noncomputable def czPlaced {n : ℕ} (u v : Fin n) (huv : u ≠ v) : PlacedGate n :=
  ⟨2, czGate, wire2 u v huv⟩

theorem hPlaced_mem_stabilizerBasis {n : ℕ} (u : Fin n) :
    (⟨(hPlaced u).arity, (hPlaced u).gate⟩ : Σ k, Gate k) ∈ stabilizerBasis :=
  Or.inl rfl

theorem sPlaced_mem_stabilizerBasis {n : ℕ} (u : Fin n) :
    (⟨(sPlaced u).arity, (sPlaced u).gate⟩ : Σ k, Gate k) ∈ stabilizerBasis :=
  Or.inr (Or.inl rfl)

theorem czPlaced_mem_stabilizerBasis {n : ℕ} (u v : Fin n) (huv : u ≠ v) :
    (⟨(czPlaced u v huv).arity, (czPlaced u v huv).gate⟩ : Σ k, Gate k) ∈ stabilizerBasis :=
  Or.inr (Or.inr rfl)

private lemma eval_placed_of_diagonal {n k : ℕ} (U : Gate k) (d : (Fin k → Bool) → ℂ)
    (hU : (U : Matrix _ _ ℂ) = Matrix.diagonal d) (A : Fin k ↪ Fin n)
    (ψ : Qubits n) (y : Fin n → Bool) :
    ((PlacedGate.mk k U A).eval ψ).ofLp y = d (y ∘ A) * ψ.ofLp y := by
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · rw [PlacedGate.matrix_apply]
    simp [hU]
  · intro x _ hxy
    rw [PlacedGate.matrix_apply]
    split_ifs with hoff
    · have hne : y ∘ A ≠ x ∘ A := fun heq ↦ hxy (funext fun j ↦ by
        by_cases hj : ∃ i, A i = j
        · obtain ⟨i, rfl⟩ := hj; exact (congrFun heq i).symm
        · exact (hoff j hj).symm)
      simp [hU, hne]
    · simp
  · intro hy; exact absurd (Finset.mem_univ y) hy

private lemma eval_sPlaced {n : ℕ} (u : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((sPlaced u).eval ψ).ofLp y = (if y u then Complex.I else 1) * ψ.ofLp y := by
  rw [sPlaced, eval_placed_of_diagonal phaseGate
    (fun b : Fin 1 → Bool ↦ if b 0 then Complex.I else 1) rfl]
  rfl

private lemma eval_czPlaced {n : ℕ} (u v : Fin n) (huv : u ≠ v) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((czPlaced u v huv).eval ψ).ofLp y = (if y u && y v then -1 else 1) * ψ.ofLp y := by
  rw [czPlaced, eval_placed_of_diagonal czGate
    (fun b : Fin 2 → Bool ↦ if b 0 && b 1 then -1 else 1) rfl]
  rfl

private lemma eval_hPlaced {n : ℕ} (u : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((hPlaced u).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y u false) +
          (if y u then -1 else 1) * ψ.ofLp (Function.update y u true)) := by
  simp only [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  let y0 : Fin n → Bool := Function.update y u false
  let y1 : Fin n → Bool := Function.update y u true
  have hne01 : y0 ≠ y1 := fun h ↦ by
    have := congrFun h u
    simp [y0, y1] at this
  rw [Finset.sum_eq_add y0 y1 hne01]
  · have hcond0 : ∀ j, (¬ ∃ i : Fin 1, wire1 u i = j) → y j = y0 j := fun j hj ↦ by
      have hju : j ≠ u := fun h ↦ hj ⟨0, h.symm⟩
      simp [y0, hju]
    have hcond1 : ∀ j, (¬ ∃ i : Fin 1, wire1 u i = j) → y j = y1 j := fun j hj ↦ by
      have hju : j ≠ u := fun h ↦ hj ⟨0, h.symm⟩
      simp [y1, hju]
    have hm0 : ((hPlaced u).matrix : Matrix _ _ ℂ) y y0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [PlacedGate.matrix_apply]
      change (if ∀ j, (¬ ∃ i : Fin 1, wire1 u i = j) → y j = y0 j then
        (Gate.hadamard : Matrix _ _ ℂ) (y ∘ wire1 u) (y0 ∘ wire1 u) else 0) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond0 h, Gate.hadamard_apply]
      have hy0u : y0 u = false := Function.update_self u false y
      simp [wire1_apply, hy0u]
    have hm1 : ((hPlaced u).matrix : Matrix _ _ ℂ) y y1 =
        (if y u then -1 else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
      rw [PlacedGate.matrix_apply]
      change (if ∀ j, (¬ ∃ i : Fin 1, wire1 u i = j) → y j = y1 j then
        (Gate.hadamard : Matrix _ _ ℂ) (y ∘ wire1 u) (y1 ∘ wire1 u) else 0) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond1 h, Gate.hadamard_apply]
      have hy1u : y1 u = true := Function.update_self u true y
      simp [wire1_apply, hy1u]
    rw [hm0, hm1]
    ring
  · intro x _ hne
    rcases hne with ⟨hx0, hx1⟩
    rw [PlacedGate.matrix_apply]
    have hnot : ¬ ∀ j, (¬ ∃ i : Fin 1, wire1 u i = j) → y j = x j := fun hoff ↦ by
      cases hxu : x u with
      | false =>
        apply hx0
        funext j
        by_cases hju : j = u
        · subst hju; simp [y0, hxu]
        · have hj : ¬ ∃ i : Fin 1, wire1 u i = j := fun ⟨_, hi⟩ ↦ hju hi.symm
          simp [y0, hju, (hoff j hj).symm]
      | true =>
        apply hx1
        funext j
        by_cases hju : j = u
        · subst hju; simp [y1, hxu]
        · have hj : ¬ ∃ i : Fin 1, wire1 u i = j := fun ⟨_, hi⟩ ↦ hju hi.symm
          simp [y1, hju, (hoff j hj).symm]
    change (if ∀ j, (¬ ∃ i : Fin 1, wire1 u i = j) → y j = x j then _ else 0) * ψ.ofLp x = 0
    simp only [hnot, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ y0) h
  · intro h; exact absurd (Finset.mem_univ y1) h

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-! ### 2. Graph States, Edge Toggling, and `allHadamardCircuit` -/

/-- Number of edges in the induced subgraph `G_s` on the support `{v | s v = true}`
(`main.tex:596-597`). -/
noncomputable def inducedEdgeCount {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n → Bool) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.1 < p.2 ∧ s p.1 = true ∧ s p.2 = true ∧ G.Adj p.1 p.2).card

private lemma inducedEdgeCount_eq_card_filter {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (s : Fin n → Bool) :
    inducedEdgeCount G s = ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p ↦ p.1 < p.2 ∧ s p.1 = true ∧ s p.2 = true ∧ G.Adj p.1 p.2).card := by
  unfold inducedEdgeCount
  congr 1
  ext p
  simp

/-- The `n`-qubit graph state `|G⟩ = 2^{-n/2} ∑_{s ∈ {0,1}^n} (-1)^{|E(G_s)|} |s⟩`
(`main.tex:596-598`). -/
noncomputable def graphState {n : ℕ} (G : SimpleGraph (Fin n)) : Qubits n :=
  WithLp.toLp 2 fun s : Fin n → Bool ↦
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) * (-1 : ℂ) ^ inducedEdgeCount G s

private lemma graphState_apply {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n → Bool) :
    (graphState G).ofLp s =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) * (-1 : ℂ) ^ inducedEdgeCount G s :=
  rfl

private lemma inducedEdgeCount_bot {n : ℕ} (s : Fin n → Bool) :
    inducedEdgeCount (⊥ : SimpleGraph (Fin n)) s = 0 := by
  classical
  rw [inducedEdgeCount_eq_card_filter]
  simp

/-- Graph obtained from `G` by toggling the adjacency of `{u, v}` (`main.tex:630, 807`). -/
def toggleEdge {V : Type*} (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧
    ((((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ ¬ G.Adj a b) ∨
      (¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ G.Adj a b))
  symm := ⟨fun a b ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hp, hna⟩ | ⟨hnp, ha⟩
    · exact Or.inl ⟨by tauto, fun hba ↦ hna hba.symm⟩
    · exact Or.inr ⟨by tauto, ha.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem toggleEdge_adj {V : Type*} (G : SimpleGraph V) (u v a b : V) :
    (toggleEdge G u v).Adj a b ↔
      a ≠ b ∧
        ((((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ ¬ G.Adj a b) ∨
          (¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) ∧ G.Adj a b)) :=
  Iff.rfl

private lemma neg_one_pow_inducedEdgeCount_toggleEdge {n : ℕ} (G : SimpleGraph (Fin n))
    {u v : Fin n} (huv : u ≠ v) (s : Fin n → Bool) :
    (-1 : ℂ) ^ inducedEdgeCount (toggleEdge G u v) s =
      (if s u && s v then -1 else 1) * (-1 : ℂ) ^ inducedEdgeCount G s := by
  classical
  rw [inducedEdgeCount_eq_card_filter, inducedEdgeCount_eq_card_filter]
  let S1 := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.1 < p.2 ∧ s p.1 = true ∧ s p.2 = true ∧ G.Adj p.1 p.2
  let S2 := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.1 < p.2 ∧ s p.1 = true ∧ s p.2 = true ∧ (toggleEdge G u v).Adj p.1 p.2
  change (-1 : ℂ) ^ S2.card = (if s u && s v then -1 else 1) * (-1 : ℂ) ^ S1.card
  by_cases hsuv : s u = true ∧ s v = true
  · simp only [hsuv.1, hsuv.2, Bool.and_self, ↓reduceIte]
    let p0 : Fin n × Fin n := if u < v then (u, v) else (v, u)
    have hp0_lt : p0.1 < p0.2 := by
      dsimp only [p0]
      split_ifs with h
      · exact h
      · exact lt_of_le_of_ne (not_lt.mp h) huv.symm
    have hp0_s : s p0.1 = true ∧ s p0.2 = true := by
      dsimp only [p0]; split_ifs
      · exact ⟨hsuv.1, hsuv.2⟩
      · exact ⟨hsuv.2, hsuv.1⟩
    have hp0_pair : ∀ p : Fin n × Fin n, p.1 < p.2 →
        (((p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)) ↔ p = p0) := fun p hlt ↦ by
      rcases p with ⟨a, b⟩
      dsimp only [p0]
      split_ifs with h
      · constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · exact absurd hlt (not_lt.mpr (le_of_lt h))
        · intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl⟩
      · have hvu : v < u := lt_of_le_of_ne (not_lt.mp h) huv.symm
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact absurd hlt (not_lt.mpr (le_of_lt hvu))
          · rfl
        · intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩
    have hp0_adj : G.Adj p0.1 p0.2 ↔ G.Adj u v := by
      dsimp only [p0]; split_ifs
      · exact Iff.rfl
      · exact G.adj_comm v u
    by_cases hadj : G.Adj u v
    · have hp0_in1 : p0 ∈ S1 := by
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp0_lt, hp0_s.1, hp0_s.2, hp0_adj.mpr hadj⟩
      have hp0_not2 : p0 ∉ S2 := by
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, toggleEdge_adj]
        rintro ⟨hlt, _, _, _, htog⟩
        have hpair : (p0.1 = u ∧ p0.2 = v) ∨ (p0.1 = v ∧ p0.2 = u) :=
          (hp0_pair p0 hlt).mpr rfl
        rcases htog with ⟨_, hna⟩ | ⟨hnp, _⟩
        · exact hna (hp0_adj.mpr hadj)
        · exact hnp hpair
      have hS1_eq : S1 = insert p0 S2 := by
        ext p
        simp only [S1, S2, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          toggleEdge_adj]
        by_cases hpeq : p = p0
        · subst hpeq
          constructor
          · intro _; exact Or.inl rfl
          · intro _; exact ⟨hp0_lt, hp0_s.1, hp0_s.2, hp0_adj.mpr hadj⟩
        · simp only [hpeq, false_or]
          constructor
          · rintro ⟨hlt, hs1, hs2, hG⟩
            have hnp := (hp0_pair p hlt).not.mpr hpeq
            exact ⟨hlt, hs1, hs2, ne_of_lt hlt, Or.inr ⟨hnp, hG⟩⟩
          · rintro ⟨hlt, hs1, hs2, _, hT⟩
            have hnp := (hp0_pair p hlt).not.mpr hpeq
            rcases hT with ⟨hp, _⟩ | ⟨_, hG⟩
            · exact absurd hp hnp
            · exact ⟨hlt, hs1, hs2, hG⟩
      rw [hS1_eq, Finset.card_insert_of_notMem hp0_not2, pow_succ]
      ring
    · have hp0_not1 : p0 ∉ S1 := by
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro ⟨_, _, _, hG⟩
        exact hadj (hp0_adj.mp hG)
      have hS2_eq : S2 = insert p0 S1 := by
        ext p
        simp only [S1, S2, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          toggleEdge_adj]
        by_cases hpeq : p = p0
        · subst hpeq
          constructor
          · intro _; exact Or.inl rfl
          · intro _
            have hpair : (p0.1 = u ∧ p0.2 = v) ∨ (p0.1 = v ∧ p0.2 = u) :=
              (hp0_pair p0 hp0_lt).mpr rfl
            exact ⟨hp0_lt, hp0_s.1, hp0_s.2, ne_of_lt hp0_lt,
              Or.inl ⟨hpair, fun hG ↦ hadj (hp0_adj.mp hG)⟩⟩
        · simp only [hpeq, false_or]
          constructor
          · rintro ⟨hlt, hs1, hs2, _, hT⟩
            have hnp := (hp0_pair p hlt).not.mpr hpeq
            rcases hT with ⟨hp, _⟩ | ⟨_, hG⟩
            · exact absurd hp hnp
            · exact ⟨hlt, hs1, hs2, hG⟩
          · rintro ⟨hlt, hs1, hs2, hG⟩
            have hnp := (hp0_pair p hlt).not.mpr hpeq
            exact ⟨hlt, hs1, hs2, ne_of_lt hlt, Or.inr ⟨hnp, hG⟩⟩
      rw [hS2_eq, Finset.card_insert_of_notMem hp0_not1, pow_succ]
      ring
  · have hbf : (s u && s v) = false := by
      cases h1 : s u <;> cases h2 : s v <;> simp_all
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, one_mul]
    have hEq : S2 = S1 := by
      ext p
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, toggleEdge_adj]
      constructor
      · rintro ⟨hlt, hs1, hs2, _, hT⟩
        have hnp : ¬ ((p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hsuv ⟨hs1, hs2⟩
          · exact hsuv ⟨hs2, hs1⟩
        rcases hT with ⟨hp, _⟩ | ⟨_, hG⟩
        · exact absurd hp hnp
        · exact ⟨hlt, hs1, hs2, hG⟩
      · rintro ⟨hlt, hs1, hs2, hG⟩
        have hnp : ¬ ((p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hsuv ⟨hs1, hs2⟩
          · exact hsuv ⟨hs2, hs1⟩
        exact ⟨hlt, hs1, hs2, ne_of_lt hlt, Or.inr ⟨hnp, hG⟩⟩
    rw [hEq]

/-- Applying `CZ` to distinct qubits `u` and `v` toggles the edge `{u, v}` of `|G⟩`
(`main.tex:630`). -/
theorem eval_czPlaced_graphState {n : ℕ} (G : SimpleGraph (Fin n)) {u v : Fin n} (huv : u ≠ v) :
    (czPlaced u v huv).eval (graphState G) = graphState (toggleEdge G u v) := by
  ext s
  rw [eval_czPlaced, graphState_apply, graphState_apply,
    neg_one_pow_inducedEdgeCount_toggleEdge G huv s]
  ring

/-- Applying Hadamard gates to all `n` qubits prepares the empty graph state `|⊥⟩` from `|0^n⟩`
(`main.tex:630`). -/
noncomputable def allHadamardCircuit (n : ℕ) : Circuit n :=
  (List.finRange n).map hPlaced

theorem isStabilizerCircuit_allHadamard (n : ℕ) :
    IsStabilizerCircuit (allHadamardCircuit n) := fun g hg ↦ by
  simp only [allHadamardCircuit, List.mem_map] at hg
  obtain ⟨u, _, rfl⟩ := hg
  exact hPlaced_mem_stabilizerBasis u

theorem length_allHadamard (n : ℕ) : (allHadamardCircuit n).length = n := by
  simp [allHadamardCircuit]

/-- Preparing `|⊥⟩` from `|0⟩^{⊗ n}` via `n` Hadamard gates (`main.tex:630, 809`). -/
theorem run_allHadamardCircuit (n : ℕ) :
    (allHadamardCircuit n).run (fun _ ↦ false) = graphState (⊥ : SimpleGraph (Fin n)) := by
  have hloop : ∀ (L : List (Fin n)), L.Nodup →
      ∀ (s : Fin n → Bool),
        (Circuit.eval (L.map hPlaced) (ket (fun _ ↦ false))).ofLp s =
          if ∀ i : Fin n, i ∉ L → s i = false then
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ L.length
          else 0 := by
    intro L
    refine List.reverseRecOn L ?_ ?_
    · intro _ s
      simp only [List.map_nil, Circuit.eval_nil, ket_apply, List.not_mem_nil, not_false_eq_true,
        forall_const, List.length_nil, pow_zero]
      by_cases hs : s = fun _ ↦ false
      · subst hs; simp
      · have hne : ¬ ∀ i, s i = false := fun hall ↦ hs (funext hall)
        simp [hs, hne]
    · intro L u ih hnd s
      have hnd_L : L.Nodup := (List.nodup_append.mp hnd).1
      have hu_not : u ∉ L := fun hu ↦ (List.nodup_append.mp hnd).2.2 u hu u List.mem_cons_self rfl
      rw [List.map_append, List.map_singleton, Circuit.eval_append, Circuit.eval_cons,
        Circuit.eval_nil, eval_hPlaced, ih hnd_L, ih hnd_L]
      have h1 : ¬ ∀ i : Fin n, i ∉ L → Function.update s u true i = false := fun h ↦ by
        have := h u hu_not
        simp at this
      have h0 : (∀ i : Fin n, i ∉ L → Function.update s u false i = false) ↔
          (∀ i : Fin n, i ∉ L ++ [u] → s i = false) := by
        constructor
        · intro h i hi
          have hiL : i ∉ L := fun hL ↦ hi (List.mem_append_left _ hL)
          have hiu : i ≠ u := fun hEq ↦ hi (List.mem_append_right _ (by simp [hEq]))
          simpa [hiu] using h i hiL
        · intro h i hiL
          by_cases hiu : i = u
          · subst hiu; simp
          · have hi : i ∉ L ++ [u] := by simp [hiL, hiu]
            simpa [hiu] using h i hi
      simp only [h1, ↓reduceIte, mul_zero, add_zero, h0, List.length_append, List.length_singleton]
      split_ifs
      · rw [pow_succ]; ring
      · simp
  ext s
  rw [Circuit.run, allHadamardCircuit, hloop (List.finRange n) (List.nodup_finRange n) s,
    graphState_apply, inducedEdgeCount_bot, pow_zero, mul_one, List.length_finRange]
  simp

/-! ### 3. Local Complementation (`lem:localComplStabilizer`) and Counterexample -/

/-- Local complementation `G * v`: toggles adjacency between every pair of distinct neighbors of `v`
(`main.tex:635-636`). -/
def localComplement {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧
    (((G.Adj v a ∧ G.Adj v b) ∧ ¬ G.Adj a b) ∨
      (¬ (G.Adj v a ∧ G.Adj v b) ∧ G.Adj a b))
  symm := ⟨fun a b ⟨hne, h⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨⟨hva, hvb⟩, hna⟩ | ⟨hn, ha⟩
    · exact Or.inl ⟨⟨hvb, hva⟩, fun hba ↦ hna hba.symm⟩
    · exact Or.inr ⟨fun ⟨hvb, hva⟩ ↦ hn ⟨hva, hvb⟩, ha.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

theorem localComplement_adj {V : Type*} (G : SimpleGraph V) (v a b : V) :
    (localComplement G v).Adj a b ↔
      a ≠ b ∧
        (((G.Adj v a ∧ G.Adj v b) ∧ ¬ G.Adj a b) ∨
          (¬ (G.Adj v a ∧ G.Adj v b) ∧ G.Adj a b)) :=
  Iff.rfl

theorem localComplement_adj_self {V : Type*} (G : SimpleGraph V) (v a : V) :
    (localComplement G v).Adj v a ↔ G.Adj v a := by
  rw [localComplement_adj]
  have hnv : ¬ G.Adj v v := G.loopless.irrefl v
  simp only [hnv, false_and, not_false_eq_true, true_and, false_or]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.ne_of_adj h, h⟩⟩

/-- **Counterexample for `lem:localComplStabilizer` (`main.tex:639`, `arXiv:2606.09785`)**:
on the complete graph `K_2` (`⊤ : SimpleGraph (Fin 2)`) at vertex `0`, applying the literal gate
sequence `H S H` on qubit `0` followed by `S` on its neighbor qubit `1` does NOT produce
`graphState (localComplement ⊤ 0)` even up to an arbitrary global phase `c : ℂ`.
The exact vertex gate required is `H S† H = H S^3 H` (proved in
`localComplement_stabilizerCircuit`). -/
theorem localComplStabilizer_literal_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let C : Circuit 2 := [hPlaced 0, sPlaced 0, hPlaced 0, sPlaced 1]
    IsStabilizerCircuit C ∧
    ∀ c : ℂ, C.eval (graphState G) ≠ c • graphState (localComplement G 0) := by
  intro G C
  refine ⟨fun g hg ↦ ?_, fun c hc ↦ ?_⟩
  · simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · exact hPlaced_mem_stabilizerBasis 0
    · exact sPlaced_mem_stabilizerBasis 0
    · exact hPlaced_mem_stabilizerBasis 0
    · exact sPlaced_mem_stabilizerBasis 1
  · have hLC : localComplement G 0 = G := by
      ext a b
      rw [localComplement_adj]
      fin_cases a <;> fin_cases b <;> simp [G]
    have h00_lhs : (C.eval (graphState G)).ofLp (fun _ ↦ false) = 1 / 2 := by
      simp only [C, Circuit.eval_cons, Circuit.eval_nil, eval_sPlaced, eval_hPlaced,
        graphState_apply]
      have hcnt0 : inducedEdgeCount G (Function.update (fun _ : Fin 2 ↦ false) 0 false) = 0 := by
        rw [inducedEdgeCount_eq_card_filter]
        simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
        intro ⟨a, b⟩ ⟨hlt, ha, hb, _⟩
        fin_cases a <;> fin_cases b <;> simp at hlt ha hb
      have hcnt1 : inducedEdgeCount G (Function.update (fun _ : Fin 2 ↦ false) 0 true) = 0 := by
        rw [inducedEdgeCount_eq_card_filter]
        simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
        intro ⟨a, b⟩ ⟨hlt, ha, hb, _⟩
        fin_cases a <;> fin_cases b <;> simp at hlt ha hb
      simp only [Function.update_self, Function.update_idem, Bool.false_eq_true, ↓reduceIte,
        one_mul, neg_one_mul, hcnt0, hcnt1, pow_zero, mul_one, pow_two]
      have hsq := inv_sqrt_two_mul_self
      calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) +
              Complex.I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
                  -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)))))
          = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
              (2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) := by ring
        _ = 1 / 2 := by rw [hsq]; ring
    have h01_lhs : (C.eval (graphState G)).ofLp (fun i ↦ i == 1) = -(1 / 2) := by
      simp only [C, Circuit.eval_cons, Circuit.eval_nil, eval_sPlaced, eval_hPlaced,
        graphState_apply]
      have hcnt0 : inducedEdgeCount G (Function.update (fun i : Fin 2 ↦ i == 1) 0 false) = 0 := by
        rw [inducedEdgeCount_eq_card_filter]
        simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
        intro ⟨a, b⟩ ⟨hlt, ha, hb, _⟩
        fin_cases a <;> fin_cases b <;> simp at hlt ha hb
      have hcnt1 : inducedEdgeCount G (Function.update (fun i : Fin 2 ↦ i == 1) 0 true) = 1 := by
        rw [inducedEdgeCount_eq_card_filter]
        have hEq : (Finset.univ.filter fun p : Fin 2 × Fin 2 ↦
            p.1 < p.2 ∧ Function.update (fun i : Fin 2 ↦ i == 1) 0 true p.1 = true ∧
            Function.update (fun i : Fin 2 ↦ i == 1) 0 true p.2 = true ∧ G.Adj p.1 p.2) =
            {(0, 1)} := by
          ext ⟨a, b⟩
          fin_cases a <;> fin_cases b <;> simp [G]
        rw [hEq, Finset.card_singleton]
      simp only [Function.update_self, Function.update_idem,
        show ((0 : Fin 2) == 1) = false from rfl, show ((1 : Fin 2) == 1) = true from rfl,
        Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, hcnt0, hcnt1, pow_zero, pow_one,
        mul_one, mul_neg, pow_two]
      have hsq := inv_sqrt_two_mul_self
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
              (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
                -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ))) +
              Complex.I * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) +
                  -(-((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)))))))
          = Complex.I * Complex.I *
              (((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) *
                (2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)))) := by ring
        _ = -(1 / 2) := by rw [hI2, hsq]; ring
    have h00_rhs : (graphState (localComplement G 0)).ofLp (fun _ ↦ false) = 1 / 2 := by
      rw [hLC, graphState_apply]
      have hcnt : inducedEdgeCount G (fun _ ↦ false) = 0 := by
        rw [inducedEdgeCount_eq_card_filter]
        simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
        intro ⟨a, b⟩ ⟨_, ha, _, _⟩; simp at ha
      rw [hcnt, pow_zero, mul_one, pow_two, inv_sqrt_two_mul_self]
    have h01_rhs : (graphState (localComplement G 0)).ofLp (fun i ↦ i == 1) = 1 / 2 := by
      rw [hLC, graphState_apply]
      have hcnt : inducedEdgeCount G (fun i : Fin 2 ↦ i == 1) = 0 := by
        rw [inducedEdgeCount_eq_card_filter]
        simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies]
        intro ⟨a, b⟩ ⟨hlt, ha, hb, _⟩
        fin_cases a <;> fin_cases b <;> simp at hlt ha hb
      rw [hcnt, pow_zero, mul_one, pow_two, inv_sqrt_two_mul_self]
    have h1 := congrArg (fun ψ : Qubits 2 ↦ ψ.ofLp (fun _ ↦ false)) hc
    have h2 := congrArg (fun ψ : Qubits 2 ↦ ψ.ofLp (fun i ↦ i == 1)) hc
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, h00_lhs, h01_lhs, h00_rhs,
      h01_rhs] at h1 h2
    have hc1 : c = 1 := by linear_combination -2 * h1
    have hc2 : c = -1 := by linear_combination -2 * h2
    rw [hc1] at hc2
    norm_num at hc2

private lemma eval_sList {n : ℕ} (L : List (Fin n)) (ψ : Qubits n) (y : Fin n → Bool) :
    (Circuit.eval (L.map sPlaced) ψ).ofLp y = Complex.I ^ (L.countP fun w ↦ y w) * ψ.ofLp y := by
  induction L generalizing ψ with
  | nil => simp
  | cons w rest ih =>
    simp only [List.map_cons, Circuit.eval_cons, ih, eval_sPlaced, List.countP_cons]
    cases y w
    · simp
    · simp only [↓reduceIte, pow_succ]; ring

private lemma eval_hs3h {n : ℕ} (v : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    (Circuit.eval ([hPlaced v, sPlaced v, sPlaced v, sPlaced v, hPlaced v] : Circuit n) ψ).ofLp y =
      if y v then
        ((1 + Complex.I) / 2) * ψ.ofLp (Function.update y v false) +
          ((1 - Complex.I) / 2) * ψ.ofLp (Function.update y v true)
      else
        ((1 - Complex.I) / 2) * ψ.ofLp (Function.update y v false) +
          ((1 + Complex.I) / 2) * ψ.ofLp (Function.update y v true) := by
  simp only [Circuit.eval_cons, Circuit.eval_nil, eval_hPlaced, eval_sPlaced,
    Function.update_self, Function.update_idem, Bool.false_eq_true, ↓reduceIte, one_mul]
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by rw [pow_two, inv_sqrt_two_mul_self]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring
  cases y v
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ring_nf
    rw [hsq, hI3]
    ring
  · simp only [↓reduceIte]
    ring_nf
    rw [hsq, hI3]
    ring

private lemma complex_phase_choose_two (k : ℕ) :
    Complex.I ^ k * ((1 - Complex.I) / 2 + (1 + Complex.I) / 2 * (-1 : ℂ) ^ k) =
      (-1 : ℂ) ^ (k.choose 2) ∧
    Complex.I ^ k * ((1 + Complex.I) / 2 + (1 - Complex.I) / 2 * (-1 : ℂ) ^ k) =
      (-1 : ℂ) ^ k * (-1 : ℂ) ^ (k.choose 2) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => constructor <;> simp <;> ring
    | 1 =>
      have h12 : Nat.choose 1 2 = 0 := rfl
      constructor
      · rw [h12]; simp only [pow_one, pow_zero]; ring_nf; rw [Complex.I_sq]; ring
      · rw [h12]; simp only [pow_one, pow_zero]; ring_nf; rw [Complex.I_sq]
    | 2 =>
      constructor
      · simp only [show Nat.choose 2 2 = 1 from rfl, pow_one, Complex.I_sq]; ring
      · simp only [show Nat.choose 2 2 = 1 from rfl, pow_one, Complex.I_sq]; ring
    | 3 =>
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring
      have h32 : Nat.choose 3 2 = 3 := rfl
      constructor
      · rw [hI3, h32]; ring_nf; rw [Complex.I_sq]
      · rw [hI3, h32]; ring_nf; rw [Complex.I_sq]; ring
    | m + 4 =>
      obtain ⟨ih1, ih2⟩ := ih m (by omega)
      have hI4 : Complex.I ^ (m + 4) = Complex.I ^ m := by
        rw [pow_add, show Complex.I ^ 4 = 1 from by
          rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; norm_num, mul_one]
      have hN4 : (-1 : ℂ) ^ (m + 4) = (-1 : ℂ) ^ m := by
        rw [pow_add]; norm_num
      have hch : (m + 4).choose 2 = m.choose 2 + 2 * (2 * m + 3) := by
        rw [Nat.choose_two_right, Nat.choose_two_right]
        have h1 : (m + 4) * (m + 4 - 1) = m * (m - 1) + 4 * (2 * m + 3) := by
          cases m with
          | zero => norm_num
          | succ r =>
            have hs1 : r + 1 + 4 - 1 = r + 4 := by omega
            have hs2 : r + 1 - 1 = r := by omega
            rw [hs1, hs2]; ring
        omega
      have hC4 : (-1 : ℂ) ^ ((m + 4).choose 2) = (-1 : ℂ) ^ (m.choose 2) := by
        rw [hch, pow_add, pow_mul]; norm_num
      rw [hI4, hN4, hC4]
      exact ⟨ih1, ih2⟩

private lemma card_lt_pairs_eq_choose_two {n : ℕ} (A : Finset (Fin n)) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p ↦ p.1 < p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A).card = A.card.choose 2 := by
  have hbij : ((Finset.univ : Finset (Fin n × Fin n)).filter
      fun p ↦ p.1 < p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A).card = (A.powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, Finset.card_pair (ne_of_lt hp.1)⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp.2.1
      · exact hp.2.2
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := hEq ▸ Finset.mem_insert_self _ _
      have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
      simp only at hp₁ hp₂ hm1 hm2
      rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
      · exact absurd hp₁.1 (lt_irrefl _)
      · rfl
      · exact absurd (lt_trans hp₁.1 hp₂.1) (lt_irrefl _)
      · exact absurd hp₁.1 (lt_irrefl _)
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      have ha : a ∈ A := hs.1 (Finset.mem_insert_self _ _)
      have hb : b ∈ A := hs.1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [hlt, ha, hb], rfl⟩
      · exact ⟨(b, a), by simp [hgt, ha, hb], by ext x; simp [or_comm]⟩
  rw [hbij, Finset.card_powersetCard]

private lemma inducedEdgeCount_update_true {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) (y : Fin n → Bool) :
    inducedEdgeCount G (Function.update y v true) =
      inducedEdgeCount G (Function.update y v false) +
        (Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ y w = true).card := by
  rw [inducedEdgeCount_eq_card_filter, inducedEdgeCount_eq_card_filter]
  let y0 := Function.update y v false
  let y1 := Function.update y v true
  let S0 := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.1 < p.2 ∧ y0 p.1 = true ∧ y0 p.2 = true ∧ G.Adj p.1 p.2
  let S1 := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.1 < p.2 ∧ y1 p.1 = true ∧ y1 p.2 = true ∧ G.Adj p.1 p.2
  let Sv := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.1 < p.2 ∧ (p.1 = v ∨ p.2 = v) ∧ y1 p.1 = true ∧ y1 p.2 = true ∧ G.Adj p.1 p.2
  change S1.card = S0.card + (Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ y w = true).card
  have hunion : S1 = S0 ∪ Sv := by
    ext ⟨a, b⟩
    simp only [S1, S0, Sv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hav : a = v
    · subst hav
      simp only [y0, y1, Function.update_self, Bool.false_eq_true, false_and, true_and, true_or]
      tauto
    · by_cases hbv : b = v
      · subst hbv
        simp only [y0, y1, Function.update_self, Function.update_of_ne hav, Bool.false_eq_true,
          false_and, true_and, or_true]
        tauto
      · simp only [y0, y1, Function.update_of_ne hav, Function.update_of_ne hbv, hav, hbv,
          or_self, false_and]
        tauto
  have hdisj : Disjoint S0 Sv := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h0 hv
    simp only [S0, Sv, Finset.mem_filter, Finset.mem_univ, true_and] at h0 hv
    rcases hv.2.1 with rfl | rfl
    · simp [y0] at h0
    · simp [y0] at h0
  have hSv_card : Sv.card = (Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ y w = true).card := by
    refine (Finset.card_bij (fun w _ ↦ if v < w then (v, w) else (w, v)) ?_ ?_ ?_).symm
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hvw : w ≠ v := (G.ne_of_adj hw.1).symm
      simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hlt
      · refine ⟨hlt, Or.inl rfl, by simp [y1], by simp [y1, hvw, hw.2], hw.1⟩
      · have hgt : w < v := lt_of_le_of_ne (not_lt.mp hlt) hvw
        refine ⟨hgt, Or.inr rfl, by simp [y1, hvw, hw.2], by simp [y1], hw.1.symm⟩
    · intro w₁ hw₁ w₂ hw₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      have h1ne : w₁ ≠ v := (G.ne_of_adj hw₁.1).symm
      have h2ne : w₂ ≠ v := (G.ne_of_adj hw₂.1).symm
      split_ifs at hEq with h1 h2
      · exact (Prod.mk.inj hEq).2
      · exact absurd (Prod.mk.inj hEq).1 h2ne.symm
      · exact absurd (Prod.mk.inj hEq).1 h1ne
      · exact (Prod.mk.inj hEq).1
    · intro ⟨a, b⟩ hab
      simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hab
      rcases hab.2.1 with rfl | rfl
      · have hbv : b ≠ a := ne_of_gt hab.1
        have hyb : y b = true := by simpa [y1, hbv] using hab.2.2.2.1
        refine ⟨b, by simp [hab.2.2.2.2, hyb], by simp [hab.1]⟩
      · have hav : a ≠ b := ne_of_lt hab.1
        have hya : y a = true := by simpa [y1, hav] using hab.2.2.1
        have hnot : ¬ b < a := not_lt.mpr (le_of_lt hab.1)
        refine ⟨a, by simp [hab.2.2.2.2.symm, hya], by simp [hnot]⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, hSv_card]

private lemma neg_one_pow_inducedEdgeCount_localComplement {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) (y : Fin n → Bool) :
    let k := (Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ y w = true).card
    (-1 : ℂ) ^ inducedEdgeCount (localComplement G v) y =
      (-1 : ℂ) ^ (k.choose 2) * (-1 : ℂ) ^ inducedEdgeCount G y := by
  classical
  intro k
  rw [inducedEdgeCount_eq_card_filter, inducedEdgeCount_eq_card_filter]
  let A := Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ y w = true
  let P := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.1 < p.2 ∧ p.1 ∈ A ∧ p.2 ∈ A
  let SG := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.1 < p.2 ∧ y p.1 = true ∧ y p.2 = true ∧ G.Adj p.1 p.2
  let SL := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.1 < p.2 ∧ y p.1 = true ∧ y p.2 = true ∧ (localComplement G v).Adj p.1 p.2
  have hPcard : P.card = k.choose 2 := by
    have hA : A.card = k := congrArg Finset.card (by ext w; simp [A])
    rw [card_lt_pairs_eq_choose_two A, hA]
  have hdiff : SL \ P = SG \ P := by
    ext ⟨a, b⟩
    simp only [SL, SG, P, A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
      localComplement_adj]
    constructor
    · rintro ⟨⟨hlt, hya, hyb, _, hLC⟩, hnotP⟩
      have hnotN : ¬ (G.Adj v a ∧ G.Adj v b) := fun hN ↦
        hnotP ⟨hlt, ⟨hN.1, hya⟩, ⟨hN.2, hyb⟩⟩
      rcases hLC with ⟨hN, _⟩ | ⟨_, hG⟩
      · exact absurd hN hnotN
      · exact ⟨⟨hlt, hya, hyb, hG⟩, hnotP⟩
    · rintro ⟨⟨hlt, hya, hyb, hG⟩, hnotP⟩
      have hnotN : ¬ (G.Adj v a ∧ G.Adj v b) := fun hN ↦
        hnotP ⟨hlt, ⟨hN.1, hya⟩, ⟨hN.2, hyb⟩⟩
      exact ⟨⟨hlt, hya, hyb, ne_of_lt hlt, Or.inr ⟨hnotN, hG⟩⟩, hnotP⟩
  have hinter : SL ∩ P = P \ (SG ∩ P) := by
    ext ⟨a, b⟩
    simp only [SL, SG, P, A, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and, localComplement_adj]
    constructor
    · rintro ⟨⟨hlt, hya, hyb, _, hLC⟩, ⟨_, ⟨hva, _⟩, ⟨hvb, _⟩⟩⟩
      have hN : G.Adj v a ∧ G.Adj v b := ⟨hva, hvb⟩
      rcases hLC with ⟨_, hna⟩ | ⟨hnotN, _⟩
      · exact ⟨⟨hlt, ⟨hva, hya⟩, ⟨hvb, hyb⟩⟩, fun h ↦ hna h.1.2.2.2⟩
      · exact absurd hN hnotN
    · rintro ⟨⟨hlt, ⟨hva, hya⟩, ⟨hvb, hyb⟩⟩, hnot⟩
      have hnotG : ¬ G.Adj a b := fun hG ↦
        hnot ⟨⟨hlt, hya, hyb, hG⟩, ⟨hlt, ⟨hva, hya⟩, ⟨hvb, hyb⟩⟩⟩
      exact ⟨⟨hlt, hya, hyb, ne_of_lt hlt, Or.inl ⟨⟨hva, hvb⟩, hnotG⟩⟩,
        ⟨hlt, ⟨hva, hya⟩, ⟨hvb, hyb⟩⟩⟩
  have hSL_split : SL.card = (SL \ P).card + (SL ∩ P).card := by
    rw [Finset.card_sdiff_add_card_inter]
  have hSG_split : SG.card = (SG \ P).card + (SG ∩ P).card := by
    rw [Finset.card_sdiff_add_card_inter]
  have hP_split : (P \ (SG ∩ P)).card + (SG ∩ P).card = P.card :=
    Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right
  have hcard_eq : SL.card + 2 * (SG ∩ P).card = SG.card + P.card := by
    rw [hSL_split, hSG_split, hdiff, hinter]
    omega
  change (-1 : ℂ) ^ SL.card = (-1 : ℂ) ^ (k.choose 2) * (-1 : ℂ) ^ SG.card
  calc (-1 : ℂ) ^ SL.card
      = (-1 : ℂ) ^ (SL.card + 2 * (SG ∩ P).card) := by
          rw [pow_add, pow_mul]; norm_num
    _ = (-1 : ℂ) ^ (SG.card + P.card) := by rw [hcard_eq]
    _ = (-1 : ℂ) ^ (k.choose 2) * (-1 : ℂ) ^ SG.card := by
          rw [hPcard, pow_add, mul_comm]

/-- **Sharp repair of Lemma `lem:localComplStabilizer`** (`main.tex:637-640`, `[LCEquiv]`):
for any `n`-qubit graph state `|G⟩` and any vertex `v : Fin n`, applying `H S^3 H` (`= H S† H`) on
qubit `v` and `S` on each neighbor of `v` in `G` is a stabilizer circuit of exact size
`5 + deg_G(v)` mapping `|G⟩` to `|G * v⟩` with exact global phase `+1`. -/
theorem localComplement_stabilizerCircuit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) :
    ∃ C : Circuit n,
      IsStabilizerCircuit C ∧
      C.length = 5 + (G.neighborFinset v).card ∧
      C.eval (graphState G) = graphState (localComplement G v) := by
  let nbrs := (G.neighborFinset v).toList
  let C : Circuit n :=
    [hPlaced v, sPlaced v, sPlaced v, sPlaced v, hPlaced v] ++ nbrs.map sPlaced
  refine ⟨C, ?_, ?_, ?_⟩
  · refine isStabilizerCircuit_append (fun g hg ↦ ?_) (fun g hg ↦ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact hPlaced_mem_stabilizerBasis v
      · exact sPlaced_mem_stabilizerBasis v
      · exact sPlaced_mem_stabilizerBasis v
      · exact sPlaced_mem_stabilizerBasis v
      · exact hPlaced_mem_stabilizerBasis v
    · simp only [List.mem_map] at hg
      obtain ⟨w, _, rfl⟩ := hg
      exact sPlaced_mem_stabilizerBasis w
  · simp [C, nbrs]; omega
  · ext y
    rw [Circuit.eval_append, eval_sList, eval_hs3h, graphState_apply, graphState_apply,
      graphState_apply]
    let k := (Finset.univ.filter fun w : Fin n ↦ G.Adj v w ∧ y w = true).card
    have hcnt_k : (nbrs.countP fun w ↦ y w) = k := by
      have hnd : nbrs.Nodup := Finset.nodup_toList _
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1
      ext w
      simp [nbrs]
    rw [hcnt_k, inducedEdgeCount_update_true G v y, pow_add]
    have hLC := neg_one_pow_inducedEdgeCount_localComplement G v y
    have hphase := complex_phase_choose_two k
    cases hy : y v with
    | false =>
      have hy0 : Function.update y v false = y := by
        funext i; by_cases hi : i = v
        · subst hi; simp [hy]
        · simp [hi]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hy0, hLC]
      calc Complex.I ^ k *
            (((1 - Complex.I) / 2) *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (-1 : ℂ) ^ inducedEdgeCount G y) +
              ((1 + Complex.I) / 2) *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
                  ((-1 : ℂ) ^ inducedEdgeCount G y * (-1 : ℂ) ^ k)))
          = (Complex.I ^ k * ((1 - Complex.I) / 2 + (1 + Complex.I) / 2 * (-1 : ℂ) ^ k)) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (-1 : ℂ) ^ inducedEdgeCount G y) := by ring
        _ = (-1 : ℂ) ^ (k.choose 2) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (-1 : ℂ) ^ inducedEdgeCount G y) := by
              rw [hphase.1]
        _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
              ((-1 : ℂ) ^ (k.choose 2) * (-1 : ℂ) ^ inducedEdgeCount G y) := by ring
    | true =>
      have hy1 : Function.update y v true = y := by
        funext i; by_cases hi : i = v
        · subst hi; simp [hy]
        · simp [hi]
      have hcnt_y : inducedEdgeCount G y = inducedEdgeCount G (Function.update y v false) + k := by
        have hstep := inducedEdgeCount_update_true G v y
        rw [hy1] at hstep
        exact hstep
      simp only [↓reduceIte]
      rw [hLC, hcnt_y, pow_add]
      calc Complex.I ^ k *
            (((1 + Complex.I) / 2) *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
                  (-1 : ℂ) ^ inducedEdgeCount G (Function.update y v false)) +
              ((1 - Complex.I) / 2) *
                ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
                  ((-1 : ℂ) ^ inducedEdgeCount G (Function.update y v false) * (-1 : ℂ) ^ k)))
          = (Complex.I ^ k * ((1 + Complex.I) / 2 + (1 - Complex.I) / 2 * (-1 : ℂ) ^ k)) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
                (-1 : ℂ) ^ inducedEdgeCount G (Function.update y v false)) := by ring
        _ = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ (k.choose 2)) *
              ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
                (-1 : ℂ) ^ inducedEdgeCount G (Function.update y v false)) := by rw [hphase.2]
        _ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
              ((-1 : ℂ) ^ (k.choose 2) *
                ((-1 : ℂ) ^ inducedEdgeCount G (Function.update y v false) * (-1 : ℂ) ^ k)) := by
              ring

end GraphStates

end

end Papers.arxiv_2606_09785
