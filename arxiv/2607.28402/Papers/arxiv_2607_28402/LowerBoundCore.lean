module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhong Nie, Wei Zi, "Nearly optimal
   quantum circuits for Boolean oracles", arXiv:2607.28402, https://arxiv.org/abs/2607.28402.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28402.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith

/-!
# Circuit Counting, Wire Compaction & Causal Light-Cone Factorization (`arXiv:2607.28402`, §3)

This module proves the structural machinery underlying the Section 3 counting and depth lower
bounds: finite enumeration of circuits over any bounded-width gate set `G`, ancilla wire
compaction via embedding pullback, disjoint-gate commutation, layered schedule reordering, and
backward causal light-cone factorization.
-/

public section

namespace Papers.arxiv_2607_28402

open Cslib.Quantum Finset Matrix

/-! ### Finite counting of bounded-width circuits over `G` -/

/-- Exact set of placed gates on `W` qubits drawn from a finite gate set `G`. -/
private noncomputable def placedGatesOver (W : ℕ) (G : Finset (Σ r, Gate r)) :
    Finset (PlacedGate W) := by
  classical
  exact G.biUnion fun g =>
    (Finset.univ : Finset (Fin g.1 ↪ Fin W)).map
      ⟨fun w => ⟨g.1, g.2, w⟩, fun w₁ w₂ h => by
        cases h; rfl⟩

private theorem mem_placedGatesOver {W : ℕ} {G : Finset (Σ r, Gate r)} {pg : PlacedGate W} :
    pg ∈ placedGatesOver W G ↔ (⟨pg.arity, pg.gate⟩ : Σ r, Gate r) ∈ G := by
  classical
  unfold placedGatesOver
  simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, hg, w, hpg⟩
    cases pg; cases hpg; exact hg
  · intro hg
    exact ⟨⟨pg.arity, pg.gate⟩, hg, pg.wires, by cases pg; rfl⟩

private theorem card_placedGatesOver_le (W k : ℕ) (G : Finset (Σ r, Gate r))
    (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k) :
    (placedGatesOver W G).card ≤ G.card * W ^ k := by
  classical
  unfold placedGatesOver
  calc (G.biUnion _).card
      ≤ ∑ g ∈ G, ((Finset.univ : Finset (Fin g.1 ↪ Fin W)).map _).card := Finset.card_biUnion_le
    _ = ∑ g ∈ G, Fintype.card (Fin g.1 ↪ Fin W) := by simp
    _ ≤ ∑ _g ∈ G, W ^ k := by
        refine Finset.sum_le_sum fun g hg => ?_
        have ⟨hg1, hgk⟩ := hG g hg
        have hinj : Function.Injective (fun e : Fin g.1 ↪ Fin W => (e : Fin g.1 → Fin W)) :=
          fun _ _ h => DFunLike.ext' h
        have h1 : Fintype.card (Fin g.1 ↪ Fin W) ≤ Fintype.card (Fin g.1 → Fin W) :=
          Fintype.card_le_of_injective _ hinj
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
        rcases eq_or_ne W 0 with rfl | hW
        · have h0 : 0 ^ g.1 = 0 := zero_pow (by omega)
          rw [h0] at h1; exact h1.trans (Nat.zero_le _)
        · exact h1.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hW) hgk)
    _ = G.card * W ^ k := by simp

/-- All circuits on `W` qubits over `G` of exact length `t`. -/
private noncomputable def circuitsOfLength (W : ℕ) (G : Finset (Σ r, Gate r)) :
    ℕ → Finset (Circuit W)
  | 0 => {[]}
  | t + 1 => by
      classical
      exact (placedGatesOver W G ×ˢ circuitsOfLength W G t).image (fun p => p.1 :: p.2)

private theorem mem_circuitsOfLength {W : ℕ} {G : Finset (Σ r, Gate r)} {t : ℕ} {C : Circuit W} :
    C ∈ circuitsOfLength W G t ↔
      Circuit.IsOver (G : Set (Σ r, Gate r)) C ∧ C.length = t := by
  classical
  induction t generalizing C with
  | zero =>
    unfold circuitsOfLength
    simp only [Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨isOver_nil _, rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  | succ t ih =>
    unfold circuitsOfLength
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨g, C', ⟨hg, hC'⟩, rfl⟩
      rw [mem_placedGatesOver] at hg
      rw [ih] at hC'
      refine ⟨?_, by simp [hC'.2]⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hg
      · exact hC'.1 x hx'
    · rintro ⟨hOver, hlen⟩
      cases C with
      | nil => simp at hlen
      | cons g C' =>
        refine ⟨g, C', ⟨mem_placedGatesOver.mpr (hOver g List.mem_cons_self), ?_⟩, rfl⟩
        rw [ih]
        exact ⟨fun x hx => hOver x (List.mem_cons_of_mem g hx), by simpa using hlen⟩

private theorem card_circuitsOfLength_le (W k : ℕ) (G : Finset (Σ r, Gate r))
    (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k) (t : ℕ) :
    (circuitsOfLength W G t).card ≤ (G.card * W ^ k) ^ t := by
  classical
  induction t with
  | zero => simp [circuitsOfLength]
  | succ t ih =>
    unfold circuitsOfLength
    calc ((placedGatesOver W G ×ˢ circuitsOfLength W G t).image (fun p => p.1 :: p.2)).card
        ≤ (placedGatesOver W G ×ˢ circuitsOfLength W G t).card := Finset.card_image_le
      _ = (placedGatesOver W G).card * (circuitsOfLength W G t).card := Finset.card_product _ _
      _ ≤ (G.card * W ^ k) * (G.card * W ^ k) ^ t :=
          Nat.mul_le_mul (card_placedGatesOver_le W k G hG) ih
      _ = (G.card * W ^ k) ^ (t + 1) := by rw [pow_succ']

/-- All circuits on `W` qubits over `G` of length at most `s`. -/
noncomputable def circuitsUpTo (W : ℕ) (G : Finset (Σ r, Gate r)) (s : ℕ) :
    Finset (Circuit W) := by
  classical
  exact (Finset.range (s + 1)).biUnion (circuitsOfLength W G)

theorem mem_circuitsUpTo {W : ℕ} {G : Finset (Σ r, Gate r)} {s : ℕ} {C : Circuit W} :
    C ∈ circuitsUpTo W G s ↔
      Circuit.IsOver (G : Set (Σ r, Gate r)) C ∧ C.length ≤ s := by
  classical
  unfold circuitsUpTo
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_circuitsOfLength]
  constructor
  · rintro ⟨t, ht, hOver, hlen⟩; exact ⟨hOver, by omega⟩
  · rintro ⟨hOver, hlen⟩; exact ⟨C.length, by omega, hOver, rfl⟩

theorem card_circuitsUpTo_le (W k : ℕ) (G : Finset (Σ r, Gate r))
    (hGne : G.Nonempty) (hW : 1 ≤ W) (hG : ∀ g ∈ G, 1 ≤ g.1 ∧ g.1 ≤ k) (s : ℕ) :
    (circuitsUpTo W G s).card ≤ (s + 1) * (G.card * W ^ k) ^ s := by
  classical
  unfold circuitsUpTo
  have hbase : 1 ≤ G.card * W ^ k :=
    Nat.mul_pos hGne.card_pos (Nat.pow_pos (by omega))
  calc ((Finset.range (s + 1)).biUnion (circuitsOfLength W G)).card
      ≤ ∑ t ∈ Finset.range (s + 1), (circuitsOfLength W G t).card := Finset.card_biUnion_le
    _ ≤ ∑ t ∈ Finset.range (s + 1), (G.card * W ^ k) ^ t :=
        Finset.sum_le_sum fun t _ => card_circuitsOfLength_le W k G hG t
    _ ≤ ∑ _t ∈ Finset.range (s + 1), (G.card * W ^ k) ^ s :=
        Finset.sum_le_sum fun t ht =>
          Nat.pow_le_pow_right hbase (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    _ = (s + 1) * (G.card * W ^ k) ^ s := by simp

/-! ### Ancilla wire compaction via embedding pullback -/

private theorem circuitWires_nil {N : ℕ} : circuitWires ([] : Circuit N) = ∅ := by
  ext q; simp [mem_circuitWires]

private theorem circuitWires_singleton {N : ℕ} (g : PlacedGate N) :
    circuitWires [g] = wireSet g := by
  ext q; simp [mem_circuitWires]

private theorem card_wireSet {N : ℕ} (g : PlacedGate N) : (wireSet g).card = g.arity := by
  have h : wireSet g = Finset.univ.image g.wires := by
    ext q; simp [mem_wireSet]
  rw [h, Finset.card_image_of_injective _ g.wires.injective, Finset.card_fin]

theorem card_circuitWires_le {N k : ℕ} (C : Circuit N) (hk : ∀ g ∈ C, g.arity ≤ k) :
    (circuitWires C).card ≤ k * C.length := by
  induction C with
  | nil => simp [circuitWires_nil]
  | cons g C ih =>
    have h1 : (circuitWires (g :: C)).card ≤ (wireSet g).card + (circuitWires C).card := by
      have hsub : circuitWires (g :: C) = wireSet g ∪ circuitWires C := by
        ext q; simp [mem_circuitWires]
      rw [hsub]; exact Finset.card_union_le _ _
    have hg : (wireSet g).card ≤ k := by
      rw [card_wireSet]; exact hk g List.mem_cons_self
    have h2 := ih fun x hx => hk x (List.mem_cons_of_mem g hx)
    simp only [List.length_cons]
    have : k * (C.length + 1) = k * C.length + k := by ring
    omega

/-- Given any set `S ⊆ Fin (D + m)` containing at most `m' ≤ m` indices `≥ D`, there is an
embedding `e : Fin (D + m') ↪ Fin (D + m)` fixing `0 .. D - 1` whose range covers `S`. -/
theorem exists_data_fixing_emb {D m m' : ℕ} (hm' : m' ≤ m) (S : Finset (Fin (D + m)))
    (hcard : (S.filter (fun q => D ≤ q.val)).card ≤ m') :
    ∃ e : Fin (D + m') ↪ Fin (D + m),
      (∀ i : Fin D, e ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩) ∧
      (∀ q ∈ S, ∃ j, e j = q) := by
  classical
  let A : Finset (Fin (D + m)) := S.filter (fun q => D ≤ q.val)
  let tail : Finset (Fin (D + m)) := Finset.univ.filter (fun q => D ≤ q.val)
  have hAtail : A ⊆ tail := fun q hq =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
  have htail_card : tail.card = m := by
    refine (Finset.card_bij (fun (i : Fin m) (_ : i ∈ Finset.univ) =>
        (⟨D + i.val, by omega⟩ : Fin (D + m))) ?_ ?_ ?_).symm.trans (by simp)
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro q hq
      have hqD : D ≤ q.val := (Finset.mem_filter.mp hq).2
      exact ⟨⟨q.val - D, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  have hAcard : A.card ≤ m' := hcard
  have hdiff : m' - A.card ≤ (tail \ A).card := by
    rw [Finset.card_sdiff_of_subset hAtail, htail_card]; omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hdiff
  have hABdisj : Disjoint A B :=
    Finset.disjoint_sdiff.mono_right hBsub
  let U : Finset (Fin (D + m)) := A ∪ B
  have hUcard : U.card = m' := by
    rw [Finset.card_union_of_disjoint hABdisj, hBcard]; omega
  have hUge : ∀ q ∈ U, D ≤ q.val := fun q hq => by
    rcases Finset.mem_union.mp hq with hqA | hqB
    · exact (Finset.mem_filter.mp hqA).2
    · exact (Finset.mem_filter.mp (Finset.sdiff_subset (hBsub hqB))).2
  let eqv : Fin m' ≃ U := (Fintype.equivFinOfCardEq (by simp [hUcard])).symm
  let e : Fin (D + m') ↪ Fin (D + m) :=
    ⟨fun j => if hj : j.val < D then ⟨j.val, by omega⟩ else (eqv ⟨j.val - D, by omega⟩).val, by
      intro a b hab
      dsimp only at hab
      by_cases ha : a.val < D <;> by_cases hb : b.val < D
      · simp only [ha, hb, ↓reduceDIte] at hab
        exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; exact this)
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hge := hUge _ (eqv ⟨b.val - D, by omega⟩).2
        have hv := congrArg Fin.val hab; dsimp at hv; omega
      · simp only [ha, hb, ↓reduceDIte] at hab
        have hge := hUge _ (eqv ⟨a.val - D, by omega⟩).2
        have hv := congrArg Fin.val hab; dsimp at hv; omega
      · simp only [ha, hb, ↓reduceDIte] at hab
        have heq := eqv.injective (Subtype.ext hab)
        have hv := congrArg Fin.val heq; dsimp at hv
        exact Fin.ext (by omega)⟩
  refine ⟨e, fun i => ?_, fun q hq => ?_⟩
  · ext; change (if hj : i.val < D then (⟨i.val, by omega⟩ : Fin (D + m)) else _).val = i.val
    simp only [i.isLt, ↓reduceDIte]
  · by_cases hqD : q.val < D
    · refine ⟨⟨q.val, by omega⟩, ?_⟩
      ext; change (if hj : q.val < D then (⟨q.val, by omega⟩ : Fin (D + m)) else _).val = q.val
      simp only [hqD, ↓reduceDIte]
    · have hqU : q ∈ U := Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hq, by omega⟩)
      let idx : Fin m' := eqv.symm ⟨q, hqU⟩
      refine ⟨⟨D + idx.val, by omega⟩, ?_⟩
      change (if hj : D + idx.val < D then _
        else (eqv ⟨D + idx.val - D, by omega⟩).val) = q
      simp only [show ¬ D + idx.val < D by omega, ↓reduceDIte]
      have hidx : (⟨D + idx.val - D, by omega⟩ : Fin m') = idx := Fin.ext (by dsimp; omega)
      rw [hidx]
      exact congrArg Subtype.val (eqv.apply_symm_apply ⟨q, hqU⟩)

/-- Pull back a circuit `C : Circuit N` along an embedding `e : Fin W ↪ Fin N` whose range covers
`circuitWires C`. -/
theorem exists_pullback_circuit {W N : ℕ} (e : Fin W ↪ Fin N) (C : Circuit N)
    (hcov : ∀ q ∈ circuitWires C, ∃ j, e j = q) :
    ∃ C' : Circuit W, Circuit.mapWires e C' = C ∧ C'.length = C.length ∧
      (∀ B, Circuit.IsOver B C → Circuit.IsOver B C') := by
  classical
  induction C with
  | nil => exact ⟨[], rfl, rfl, fun B _ => isOver_nil B⟩
  | cons g C ih =>
    have hcov_g : ∀ i : Fin g.arity, ∃ j : Fin W, e j = g.wires i := fun i =>
      hcov (g.wires i) (mem_circuitWires.mpr ⟨g, List.mem_cons_self, mem_wireSet.mpr ⟨i, rfl⟩⟩)
    let w' : Fin g.arity ↪ Fin W :=
      ⟨fun i => (hcov_g i).choose, fun i₁ i₂ h => by
        dsimp only at h
        apply g.wires.injective
        rw [← (hcov_g i₁).choose_spec, ← (hcov_g i₂).choose_spec, h]⟩
    let g' : PlacedGate W := ⟨g.arity, g.gate, w'⟩
    have hg' : g'.mapWires e = g := by
      cases g with
      | mk ar gt ws =>
        change PlacedGate.mk ar gt (w'.trans e) = PlacedGate.mk ar gt ws
        congr 1; exact DFunLike.ext _ _ fun i => (hcov_g i).choose_spec
    have hcov_C : ∀ q ∈ circuitWires C, ∃ j, e j = q := fun q hq => by
      rw [mem_circuitWires] at hq
      rcases hq with ⟨x, hx, hxq⟩
      exact hcov q (mem_circuitWires.mpr ⟨x, List.mem_cons_of_mem g hx, hxq⟩)
    obtain ⟨C', hmap, hlen, hOver⟩ := ih hcov_C
    refine ⟨g' :: C', ?_, by simp [hlen], fun B hB => ?_⟩
    · simp only [Circuit.mapWires_cons, hg', hmap]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hB g List.mem_cons_self
      · exact hOver B (fun y hy => hB y (List.mem_cons_of_mem g hy)) x hx'

/-- If `C = Circuit.mapWires e C'` where `e : Fin (D + m') ↪ Fin (D + m)` fixes `0 .. D - 1`,
then `C'` reproduces the basis action of `C` on all `|z, 0^{m'}⟩` states. -/
theorem eval_ket_pullback_padZero {D m m' : ℕ} (e : Fin (D + m') ↪ Fin (D + m))
    (he : ∀ i : Fin D, e ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩)
    (C' : Circuit (D + m')) (z w : Fin D → Bool)
    (hact : Circuit.eval (Circuit.mapWires e C') (ket (padZero D m z)) = ket (padZero D m w)) :
    Circuit.eval C' (ket (padZero D m' z)) = ket (padZero D m' w) := by
  have hcomp_pad : ∀ u : Fin D → Bool, padZero D m u ∘ e = padZero D m' u := fun u => by
    funext j
    simp only [Function.comp_apply, padZero_apply]
    by_cases hj : j.val < D
    · have hej : e j = ⟨j.val, by omega⟩ := by
        have : j = ⟨j.val, by omega⟩ := rfl
        simpa [← this] using he ⟨j.val, hj⟩
      simp [hej, hj]
    · have hge : ¬ (e j).val < D := by
        intro hlt
        have heq : e ⟨(e j).val, by omega⟩ = e j := by
          simpa using he ⟨(e j).val, hlt⟩
        have hv := congrArg Fin.val (e.injective heq); dsimp at hv; omega
      simp [hj, hge]
  have hagree : AgreeOff e (padZero D m w) (padZero D m z) := fun q hq => by
    have hge : ¬ q.val < D := by
      intro hlt
      exact hq ⟨q.val, by omega⟩ (by simpa using he ⟨q.val, hlt⟩)
    simp [padZero_apply, hge]
  have hket_entry : ∀ y : Fin (D + m') → Bool,
      (Circuit.eval C' (ket (padZero D m' z))).ofLp y = (ket (padZero D m' w)).ofLp y := by
    intro y
    let Y : Fin (D + m) → Bool := glue e y (padZero D m z)
    have hY_off : AgreeOff e Y (padZero D m z) := agreeOff_glue e y _
    have h1 := congrArg (fun ψ : Qubits (D + m) => ψ.ofLp Y) hact
    rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, ite_eq_left hY_off, glue_comp,
      hcomp_pad z, ← Circuit.eval_ket_apply] at h1
    rw [h1, ket_apply, ket_apply]
    have hiff : Y = padZero D m w ↔ y = padZero D m' w := by
      constructor
      · intro hY; dsimp only [Y] at hY; rw [← glue_comp e y (padZero D m z), hY, hcomp_pad w]
      · intro hy
        rw [← glue_comp_of_agreeOff hagree, hcomp_pad w, ← hy]
    exact if_congr hiff rfl rfl
  ext y; exact hket_entry y

/-! ### Disjoint-gate commutation and causal light cone -/

/-- Two placed gates on disjoint wire sets have commuting unitaries. -/
theorem placedGate_matrix_mul_comm_of_disjoint {N : ℕ} (g₁ g₂ : PlacedGate N)
    (hdisj : Disjoint (wireSet g₁) (wireSet g₂)) :
    g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix := by
  have hne : ∀ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i ≠ g₂.wires j := fun i j heq =>
    Finset.disjoint_left.mp hdisj
      (mem_wireSet.mpr ⟨i, rfl⟩) (mem_wireSet.mpr ⟨j, heq.symm⟩)
  have hprod : ∀ (a b : PlacedGate N), (∀ i j, a.wires i ≠ b.wires j) →
      ∀ y x : Fin N → Bool,
        ((a.matrix * b.matrix : unitaryGroup (Fin N → Bool) ℂ) : Matrix _ _ ℂ) y x =
        if ∀ q, (¬∃ i, a.wires i = q) → (¬∃ j, b.wires j = q) → y q = x q then
          (a.gate : Matrix _ _ ℂ) (y ∘ a.wires) (x ∘ a.wires) *
          (b.gate : Matrix _ _ ℂ) (y ∘ b.wires) (x ∘ b.wires)
        else 0 := by
    intro a b hab y x
    rw [Submonoid.coe_mul, Matrix.mul_apply]
    simp only [PlacedGate.matrix_apply, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
    let z₀ : Fin N → Bool := glue b.wires (y ∘ b.wires) x
    have hz₀_a : z₀ ∘ a.wires = x ∘ a.wires := by
      funext i; exact glue_of_not b.wires _ x fun j hj => hab i j hj.symm
    have hz₀_b : z₀ ∘ b.wires = y ∘ b.wires := glue_comp b.wires _ x
    have huniq : ∀ z : Fin N → Bool,
        ((∀ q, (¬∃ j, b.wires j = q) → z q = x q) ∧
         (∀ q, (¬∃ i, a.wires i = q) → y q = z q)) ↔
        (z = z₀ ∧ ∀ q, (¬∃ i, a.wires i = q) → (¬∃ j, b.wires j = q) → y q = x q) := by
      intro z
      constructor
      · rintro ⟨hb, ha⟩
        refine ⟨funext fun q => ?_, fun q hqa hqb => (ha q hqa).trans (hb q hqb)⟩
        by_cases hqb : ∃ j, b.wires j = q
        · rcases hqb with ⟨j, rfl⟩
          dsimp only [z₀]
          rw [glue_apply_emb, Function.comp_apply]
          exact (ha (b.wires j) fun ⟨i, hi⟩ => hab i j hi).symm
        · dsimp only [z₀]
          rw [glue_of_not b.wires _ x (forall_not_of_not_exists hqb)]
          exact hb q hqb
      · rintro ⟨rfl, hxy⟩
        refine ⟨fun q hqb => ?_, fun q hqa => ?_⟩
        · dsimp only [z₀]
          exact glue_of_not b.wires _ x (forall_not_of_not_exists hqb)
        · by_cases hqb : ∃ j, b.wires j = q
          · rcases hqb with ⟨j, rfl⟩; simp [z₀]
          · dsimp only [z₀]
            rw [glue_of_not b.wires _ x (forall_not_of_not_exists hqb)]
            exact hxy q hqa hqb
    have hsum : (∑ z : Fin N → Bool,
        if (∀ q, (¬∃ j, b.wires j = q) → z q = x q) ∧
           (∀ q, (¬∃ i, a.wires i = q) → y q = z q) then
          (a.gate : Matrix _ _ ℂ) (y ∘ a.wires) (z ∘ a.wires) *
          (b.gate : Matrix _ _ ℂ) (z ∘ b.wires) (x ∘ b.wires)
        else 0) =
      ∑ z : Fin N → Bool,
        if z = z₀ ∧ ∀ q, (¬∃ i, a.wires i = q) → (¬∃ j, b.wires j = q) → y q = x q then
          (a.gate : Matrix _ _ ℂ) (y ∘ a.wires) (z ∘ a.wires) *
          (b.gate : Matrix _ _ ℂ) (z ∘ b.wires) (x ∘ b.wires)
        else 0 :=
      Finset.sum_congr rfl fun z _ => if_congr (huniq z) rfl rfl
    rw [hsum, Finset.sum_eq_single z₀]
    · simp only [true_and]
      rw [hz₀_a, hz₀_b]
    · intro z _ hz; simp [hz]
    · intro h; exact absurd (Finset.mem_univ z₀) h
  apply Subtype.ext
  ext y x
  rw [hprod g₁ g₂ hne y x, hprod g₂ g₁ (fun j i h => hne i j h.symm) y x]
  have hiff : (∀ q, (¬∃ i, g₁.wires i = q) → (¬∃ j, g₂.wires j = q) → y q = x q) ↔
      (∀ q, (¬∃ j, g₂.wires j = q) → (¬∃ i, g₁.wires i = q) → y q = x q) :=
    ⟨fun h q h₂ h₁ => h q h₁ h₂, fun h q h₁ h₂ => h q h₂ h₁⟩
  rw [if_congr hiff (mul_comm _ _) rfl]

/-- Two wire-disjoint circuits have commuting unitaries. -/
theorem circuit_matrix_mul_comm_of_disjoint {N : ℕ} (C₁ C₂ : Circuit N)
    (hdisj : CircuitsDisjoint C₁ C₂) :
    Circuit.matrix C₁ * Circuit.matrix C₂ = Circuit.matrix C₂ * Circuit.matrix C₁ := by
  rw [circuitsDisjoint_iff] at hdisj
  induction C₁ with
  | nil => simp
  | cons g C₁ ih =>
    have hdg : Disjoint (wireSet g) (circuitWires C₂) := by
      refine hdisj.mono_left fun q hq => ?_
      exact mem_circuitWires.mpr ⟨g, List.mem_cons_self, hq⟩
    have hdC : Disjoint (circuitWires C₁) (circuitWires C₂) := by
      refine hdisj.mono_left fun q hq => ?_
      rw [mem_circuitWires] at hq
      rcases hq with ⟨x, hx, hxq⟩
      exact mem_circuitWires.mpr ⟨x, List.mem_cons_of_mem g hx, hxq⟩
    have hgC₂ : g.matrix * Circuit.matrix C₂ = Circuit.matrix C₂ * g.matrix := by
      clear ih hdisj hdC
      induction C₂ with
      | nil => simp
      | cons g₂ C₂' ih₂ =>
        have hg12 : Disjoint (wireSet g) (wireSet g₂) := by
          refine hdg.mono_right fun q hq => ?_
          exact mem_circuitWires.mpr ⟨g₂, List.mem_cons_self, hq⟩
        have hgC₂' : Disjoint (wireSet g) (circuitWires C₂') := by
          refine hdg.mono_right fun q hq => ?_
          rw [mem_circuitWires] at hq
          rcases hq with ⟨x, hx, hxq⟩
          exact mem_circuitWires.mpr ⟨x, List.mem_cons_of_mem g₂ hx, hxq⟩
        simp only [Circuit.matrix_cons]
        rw [← mul_assoc, ih₂ hgC₂', mul_assoc, placedGate_matrix_mul_comm_of_disjoint g g₂ hg12,
          ← mul_assoc]
    simp only [Circuit.matrix_cons]
    rw [mul_assoc, hgC₂, ← mul_assoc, ih hdC, mul_assoc]

/-- Reordering a circuit by a valid schedule preserves `Circuit.matrix` and splits the circuit
into `d` pairwise wire-disjoint layers. -/
private theorem exists_layered_decomposition {N d : ℕ} (C : Circuit N)
    (hpos : ∀ g ∈ C, 0 < g.arity) (hd : circuitDepth C ≤ d) :
    ∃ layers : Fin d → Circuit N,
      (∀ r : Fin d, (layers r).Pairwise (fun g₁ g₂ => Disjoint (wireSet g₁) (wireSet g₂))) ∧
      (∀ r : Fin d, ∀ g ∈ layers r, g ∈ C) ∧
      Circuit.matrix C = Circuit.matrix ((List.finRange d).flatMap layers) := by
  classical
  obtain ⟨t, ht_valid, ht_lt⟩ := exists_validSchedule_lt_circuitDepth C hpos
  -- Build a scheduled list `(gate, time)` and sort it by `time` via insertion sort,
  -- noting that any inversion `(g₁, t₁)` before `(g₂, t₂)` with `t₂ ≤ t₁` has disjoint wires!
  let tagged : List (PlacedGate N × ℕ) :=
    (List.finRange C.length).map fun i => (C.get i, t i)
  have htag_map : tagged.map Prod.fst = C := by
    simp only [tagged, List.map_map]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp
  have htag_lt : ∀ p ∈ tagged, p.2 < d := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact lt_of_lt_of_le (ht_lt i) hd
  have htag_valid :
      tagged.Pairwise (fun p q => ¬ Disjoint (wireSet p.1) (wireSet q.1) → p.2 < q.2) := by
    simp only [tagged, List.pairwise_map]
    have hlt_pw : (List.finRange C.length).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp [hij]
    exact hlt_pw.imp fun {i j} hij hnd => (isValidSchedule_iff C t).mp ht_valid i j hij hnd
  -- Insert a pair into a sorted tagged list, preserving matrix and validity when all later pairs
  -- commute past earlier ones with larger timestamp.
  let ins : PlacedGate N × ℕ → List (PlacedGate N × ℕ) → List (PlacedGate N × ℕ) :=
    fun x => List.rec [x] fun y ys ih => if x.2 ≤ y.2 then x :: y :: ys else y :: ih
  have hins_mem : ∀ x l p, p ∈ ins x l ↔ p = x ∨ p ∈ l := by
    intro x l
    induction l with
    | nil => intro p; simp [ins]
    | cons y ys ih =>
      intro p
      change p ∈ (if x.2 ≤ y.2 then x :: y :: ys else y :: ins x ys) ↔ _
      split_ifs
      · simp
      · simp only [List.mem_cons, ih]; tauto
  have hins_sorted : ∀ x l, l.Pairwise (fun p q => p.2 ≤ q.2) →
      (ins x l).Pairwise (fun p q => p.2 ≤ q.2) := by
    intro x l hl
    induction l with
    | nil => simp [ins]
    | cons y ys ih =>
      change (if x.2 ≤ y.2 then x :: y :: ys else y :: ins x ys).Pairwise _
      obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hl
      split_ifs with hxy
      · refine List.pairwise_cons.mpr ⟨fun q hq => ?_, hl⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hxy
        · exact hxy.trans (hy q hq')
      · refine List.pairwise_cons.mpr ⟨fun q hq => ?_, ih hys⟩
        rw [hins_mem] at hq
        rcases hq with rfl | hq'
        · omega
        · exact hy q hq'
  have hins_valid : ∀ x l,
      (∀ q ∈ l, ¬ Disjoint (wireSet x.1) (wireSet q.1) → x.2 < q.2) →
      l.Pairwise (fun p q => ¬ Disjoint (wireSet p.1) (wireSet q.1) → p.2 < q.2) →
      (ins x l).Pairwise (fun p q => ¬ Disjoint (wireSet p.1) (wireSet q.1) → p.2 < q.2) := by
    intro x l hx hl
    induction l with
    | nil => simp [ins]
    | cons y ys ih =>
      change (if x.2 ≤ y.2 then x :: y :: ys else y :: ins x ys).Pairwise _
      obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hl
      split_ifs with hxy
      · exact List.pairwise_cons.mpr ⟨hx, hl⟩
      · refine List.pairwise_cons.mpr ⟨fun q hq hnd => ?_,
            ih (fun q hq => hx q (List.mem_cons_of_mem y hq)) hys⟩
        rw [hins_mem] at hq
        rcases hq with rfl | hq'
        · exact absurd (hx y List.mem_cons_self (fun hd => hnd hd.symm)) (by omega)
        · exact hy q hq' hnd
  have hins_mat : ∀ x l,
      (∀ q ∈ l, ¬ Disjoint (wireSet x.1) (wireSet q.1) → x.2 < q.2) →
      Circuit.matrix ((ins x l).map Prod.fst) = Circuit.matrix (x.1 :: l.map Prod.fst) := by
    intro x l hx
    induction l with
    | nil => rfl
    | cons y ys ih =>
      change Circuit.matrix ((if x.2 ≤ y.2 then x :: y :: ys else y :: ins x ys).map Prod.fst) = _
      split_ifs with hxy
      · rfl
      · have hdisj : Disjoint (wireSet x.1) (wireSet y.1) := by
          by_contra hnd
          have := hx y List.mem_cons_self hnd
          omega
        simp only [List.map_cons, Circuit.matrix_cons]
        rw [ih (fun q hq => hx q (List.mem_cons_of_mem y hq)), Circuit.matrix_cons,
          mul_assoc, placedGate_matrix_mul_comm_of_disjoint x.1 y.1 hdisj, ← mul_assoc]
  -- Insertion-sort `tagged`
  let sort : List (PlacedGate N × ℕ) → List (PlacedGate N × ℕ) :=
    List.rec [] fun x _ ih => ins x ih
  have hsort_props : ∀ l : List (PlacedGate N × ℕ),
      l.Pairwise (fun p q => ¬ Disjoint (wireSet p.1) (wireSet q.1) → p.2 < q.2) →
      (∀ p, p ∈ sort l ↔ p ∈ l) ∧
      (sort l).Pairwise (fun p q => p.2 ≤ q.2) ∧
      (sort l).Pairwise (fun p q => ¬ Disjoint (wireSet p.1) (wireSet q.1) → p.2 < q.2) ∧
      Circuit.matrix ((sort l).map Prod.fst) = Circuit.matrix (l.map Prod.fst) := by
    intro l hl
    induction l with
    | nil => exact ⟨fun _ => Iff.rfl, .nil, .nil, rfl⟩
    | cons x xs ih =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hl
      obtain ⟨hmem, hsorted, hval, hmat⟩ := ih hxs
      have hx' : ∀ q ∈ sort xs, ¬ Disjoint (wireSet x.1) (wireSet q.1) → x.2 < q.2 :=
        fun q hq => hx q ((hmem q).mp hq)
      refine ⟨fun p => ?_, hins_sorted x _ hsorted, hins_valid x _ hx' hval, ?_⟩
      · change p ∈ ins x (sort xs) ↔ _; rw [hins_mem, hmem, List.mem_cons]
      · change Circuit.matrix ((ins x (sort xs)).map Prod.fst) = _
        rw [hins_mat x (sort xs) hx', Circuit.matrix_cons, hmat, List.map_cons,
          Circuit.matrix_cons]
  obtain ⟨hsmem, hssorted, hsval, hsmat⟩ := hsort_props tagged htag_valid
  -- Partition `sort tagged` by layer `r : Fin d`
  let layers : Fin d → Circuit N := fun r =>
    ((sort tagged).filter (fun p => p.2 == r.val)).map Prod.fst
  have hconcat : ∀ (k : ℕ) (hk : k ≤ d) (L : List (PlacedGate N × ℕ)),
      L.Pairwise (fun p q => p.2 ≤ q.2) → (∀ p ∈ L, p.2 < k) →
      ((List.finRange k).flatMap fun r => L.filter (fun p => p.2 == r.val)) = L := by
    intro k hk
    induction k with
    | zero =>
      intro L _ hlt
      cases L with
      | nil => rfl
      | cons p _ => exact absurd (hlt p List.mem_cons_self) (Nat.not_lt_zero _)
    | succ k ih =>
      intro L hsorted hlt
      have hfr : List.finRange (k + 1) =
          (List.finRange k).map Fin.castSucc ++ [Fin.last k] := List.finRange_succ_last
      rw [hfr, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
      -- Split sorted list `L` into `< k` prefix and `= k` suffix
      let Llt := L.filter (fun p => decide (p.2 < k))
      let Leq := L.filter (fun p => p.2 == k)
      have hsplit : L = Llt ++ Leq := by
        induction L with
        | nil => rfl
        | cons p ps ihL =>
          obtain ⟨hp, hps⟩ := List.pairwise_cons.mp hsorted
          have hplt : p.2 < k + 1 := hlt p List.mem_cons_self
          have hpslt : ∀ q ∈ ps, q.2 < k + 1 := fun q hq => hlt q (List.mem_cons_of_mem p hq)
          by_cases hpk : p.2 < k
          · simp only [Llt, Leq, List.filter_cons, decide_eq_true hpk,
              beq_eq_false_iff_ne.mpr (show p.2 ≠ k by omega), ↓reduceIte,
              List.cons_append]
            congr 1
            exact ihL hps hpslt
          · have hp_eq : p.2 = k := by omega
            have hall_k : ∀ q ∈ ps, q.2 = k := fun q hq => by
              have h1 := hp q hq; have h2 := hpslt q hq; omega
            have hlt_nil : ps.filter (fun q => decide (q.2 < k)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro q hq; simp [hall_k q hq]
            have heq_all : ps.filter (fun q => q.2 == k) = ps := by
              rw [List.filter_eq_self]
              intro q hq; simp [hall_k q hq]
            simp [Llt, Leq, hp_eq, hlt_nil, heq_all]
      have hflt : ∀ r : Fin k,
          L.filter (fun p => p.2 == r.val) = Llt.filter (fun p => p.2 == r.val) := fun r => by
        rw [hsplit, List.filter_append]
        have hnil : Leq.filter (fun p => p.2 == r.val) = [] := by
          rw [List.filter_eq_nil_iff]
          intro p hp
          have hpk : p.2 = k := by simpa [Leq] using (List.mem_filter.mp hp).2
          have hrk : r.val < k := r.isLt
          simp; omega
        rw [hnil, List.append_nil]
      have h1 :
          ((List.finRange k).flatMap fun r => L.filter (fun p => p.2 == (Fin.castSucc r).val)) =
          Llt := by
        have : (fun r : Fin k => L.filter (fun p => p.2 == (Fin.castSucc r).val)) =
            fun r : Fin k => Llt.filter (fun p => p.2 == r.val) := funext hflt
        rw [this]
        exact ih (by omega) Llt (hsorted.filter _) fun p hp => by
          simpa using (List.mem_filter.mp hp).2
      rw [h1]
      exact hsplit.symm
  refine ⟨layers, fun r => ?_, fun r g hg => ?_, ?_⟩
  · simp only [layers, List.pairwise_map]
    refine (hsval.filter _).imp_of_mem fun {p q} hp hq hnd => ?_
    have hpr : p.2 = r.val := by simpa using (List.mem_filter.mp hp).2
    have hqr : q.2 = r.val := by simpa using (List.mem_filter.mp hq).2
    by_contra hnot
    have := hnd hnot
    omega
  · simp only [layers, List.mem_map, List.mem_filter] at hg
    rcases hg with ⟨p, ⟨hp, _⟩, rfl⟩
    rw [hsmem] at hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact List.get_mem C i
  · rw [← htag_map, ← hsmat]
    have hflat : (List.finRange d).flatMap layers =
        ((List.finRange d).flatMap fun r =>
          (sort tagged).filter (fun p => p.2 == r.val)).map Prod.fst := by
      simp [layers, List.map_flatMap]
    rw [hflat, hconcat d le_rfl (sort tagged) hssorted (fun p hp => htag_lt p ((hsmem p).mp hp))]

/-- **Causal light-cone extraction**: any circuit `C : Circuit N` of depth `≤ d` over gates of
arity `1 ≤ r ≤ k` factors (with identical unitary matrix) as `C_cone ++ C_rest` where `C_cone`
has length `≤ b * ∑_{j < d} k^j`, touches at most `b * k^d` wires total, and `C_rest` is
completely wire-disjoint from the `b`-element target wire set `T`. -/
theorem exists_lightCone_split {N d k : ℕ} (hk : 2 ≤ k) (C : Circuit N)
    (hG : ∀ g ∈ C, 1 ≤ g.arity ∧ g.arity ≤ k) (hd : circuitDepth C ≤ d)
    (T : Finset (Fin N)) :
    ∃ C_cone C_rest : Circuit N,
      (∀ g ∈ C_cone, g ∈ C) ∧
      C_cone.length ≤ T.card * ((k ^ d - 1) / (k - 1)) ∧
      (circuitWires C_cone).card ≤ T.card * k ^ d ∧
      Disjoint (circuitWires C_rest) T ∧
      Circuit.matrix C = Circuit.matrix (C_cone ++ C_rest) := by
  classical
  obtain ⟨layers, hpw, hsub, hmat⟩ := exists_layered_decomposition C (fun g hg => (hG g hg).1) hd
  -- Auxiliary geometric-sum identity: `(k - 1) ∣ (k ^ m - 1)` and step recursion.
  have hgeom_succ : ∀ m : ℕ, (k ^ (m + 1) - 1) / (k - 1) = (k ^ m - 1) / (k - 1) + k ^ m := by
    intro m
    have hdvd : k - 1 ∣ k ^ m - 1 := by
      have := Nat.sub_dvd_pow_sub_pow k 1 m
      simpa using this
    have hk1 : 0 < k - 1 := by omega
    have h1 : 1 ≤ k ^ m := Nat.one_le_pow m k (by omega)
    have h2 : k ^ (m + 1) - 1 = (k ^ m - 1) + k ^ m * (k - 1) := by
      rw [pow_succ]
      zify [h1, show 1 ≤ k ^ m * k from Nat.one_le_pow (m + 1) k (by omega),
        show 1 ≤ k by omega]
      ring
    rw [h2, Nat.add_mul_div_right _ _ hk1]
  -- Induction on the number of layers `m` from right to left (peeling the last layer first).
  suffices hrec : ∀ (m : ℕ) (L : Fin m → Circuit N),
      (∀ r, (L r).Pairwise (fun g₁ g₂ => Disjoint (wireSet g₁) (wireSet g₂))) →
      (∀ r, ∀ g ∈ L r, g ∈ C) →
      ∀ S : Finset (Fin N),
      ∃ C_cone C_rest : Circuit N,
        (∀ g ∈ C_cone, g ∈ C) ∧
        C_cone.length ≤ S.card * ((k ^ m - 1) / (k - 1)) ∧
        (circuitWires C_cone ∪ S).card ≤ S.card * k ^ m ∧
        Disjoint (circuitWires C_rest) S ∧
        Circuit.matrix ((List.finRange m).flatMap L) = Circuit.matrix (C_cone ++ C_rest) by
    obtain ⟨C_cone, C_rest, h1, h2, h3, h4, h5⟩ := hrec d layers hpw hsub T
    exact ⟨C_cone, C_rest, h1, h2,
      (Finset.card_le_card Finset.subset_union_left).trans h3, h4, hmat.trans h5⟩
  intro m
  induction m with
  | zero =>
    intro L _ _ S
    refine ⟨[], [], fun _ h => absurd h (List.not_mem_nil), by simp,
      by simp [circuitWires_nil], ?_, by simp⟩
    simp [circuitWires_nil]
  | succ m ih =>
    intro L hpwL hsubL S
    -- Split `List.finRange (m + 1)` into prefix `Fin m` and last layer `lastL := L (Fin.last m)`.
    let lastL : Circuit N := L (Fin.last m)
    let A : Circuit N := lastL.filter (fun g => decide (¬ Disjoint (wireSet g) S))
    let B : Circuit N := lastL.filter (fun g => decide (Disjoint (wireSet g) S))
    -- Since `lastL` is wire-disjoint, `A` and `B` commute and `lastL.matrix = (A ++ B).matrix`.
    have hsplit_layer : ∀ (l : Circuit N),
        l.Pairwise (fun g₁ g₂ => Disjoint (wireSet g₁) (wireSet g₂)) →
        Circuit.matrix l = Circuit.matrix
          (l.filter (fun g => decide (¬ Disjoint (wireSet g) S)) ++
           l.filter (fun g => decide (Disjoint (wireSet g) S))) := by
      intro l hl
      induction l with
      | nil => simp
      | cons g gs ihg =>
        obtain ⟨hg, hgs⟩ := List.pairwise_cons.mp hl
        by_cases hgd : Disjoint (wireSet g) S
        · simp only [List.filter_cons, decide_eq_true hgd, decide_eq_false (not_not.mpr hgd),
            Bool.false_eq_true, ↓reduceIte, Circuit.matrix_cons, Circuit.matrix_append]
          rw [ihg hgs, Circuit.matrix_append]
          have hdisj_gA : Disjoint (wireSet g)
              (circuitWires (gs.filter (fun x => decide (¬ Disjoint (wireSet x) S)))) := by
            rw [Finset.disjoint_right]
            intro q hq
            rw [mem_circuitWires] at hq
            rcases hq with ⟨x, hx, hxq⟩
            exact Finset.disjoint_right.mp (hg x (List.mem_filter.mp hx).1) hxq
          have hcomm : Circuit.matrix [g] *
              Circuit.matrix (gs.filter (fun x => decide (¬ Disjoint (wireSet x) S))) =
              Circuit.matrix (gs.filter (fun x => decide (¬ Disjoint (wireSet x) S))) *
              Circuit.matrix [g] :=
            circuit_matrix_mul_comm_of_disjoint [g] _ (by
              rw [circuitsDisjoint_iff, circuitWires_singleton]; exact hdisj_gA)
          simp only [Circuit.matrix_cons, Circuit.matrix_nil, one_mul] at hcomm
          rw [mul_assoc, ← hcomm, ← mul_assoc]
        · simp only [List.filter_cons, decide_eq_true hgd, decide_eq_false hgd,
            Bool.false_eq_true, ↓reduceIte, List.cons_append, Circuit.matrix_cons,
            Circuit.matrix_append]
          rw [ihg hgs, Circuit.matrix_append, mul_assoc]
    have hlast_mat : Circuit.matrix lastL = Circuit.matrix (A ++ B) :=
      hsplit_layer lastL (hpwL (Fin.last m))
    -- Bounds on `A.length` and `S' := circuitWires A ∪ S`:
    have hApw : A.Pairwise (fun g₁ g₂ => Disjoint (wireSet g₁) (wireSet g₂)) :=
      (hpwL (Fin.last m)).filter _
    have hA_len : A.length ≤ S.card := by
      have hhit : ∀ g ∈ A, ∃ q ∈ S, q ∈ wireSet g := fun g hg => by
        have hnd : ¬ Disjoint (wireSet g) S := by simpa [A] using (List.mem_filter.mp hg).2
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨q, hqg, hqS⟩; exact ⟨q, hqS, hqg⟩
      have hcard_fn : ∀ (l : Circuit N),
          l.Pairwise (fun g₁ g₂ => Disjoint (wireSet g₁) (wireSet g₂)) →
          (∀ g ∈ l, ∃ q ∈ S, q ∈ wireSet g) → l.length ≤ S.card := by
        intro l hl hhit
        let f : Fin l.length → Fin N := fun i => (hhit (l.get i) (List.get_mem l i)).choose
        have hf_mem : ∀ i, f i ∈ S := fun i => (hhit (l.get i) (List.get_mem l i)).choose_spec.1
        have hf_inj : Function.Injective f := by
          intro i j hij
          by_contra hne
          have hdisj : Disjoint (wireSet (l.get i)) (wireSet (l.get j)) := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact List.pairwise_iff_get.mp hl i j hlt
            · exact (List.pairwise_iff_get.mp hl j i hgt).symm
          have hf : f i = f j := hij
          dsimp only [f] at hf
          exact Finset.disjoint_left.mp hdisj
            (hhit (l.get i) (List.get_mem l i)).choose_spec.2
            (by rw [hf]; exact (hhit (l.get j) (List.get_mem l j)).choose_spec.2)
        calc l.length = Fintype.card (Fin l.length) := (Fintype.card_fin _).symm
          _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
          _ ≤ S.card := Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hf_mem i)
      exact hcard_fn A hApw hhit
    let S' : Finset (Fin N) := circuitWires A ∪ S
    have hS'_card : S'.card ≤ k * S.card := by
      -- Each `g ∈ A` intersects `S` in `≥ 1` wire and has `≤ k` wires, adding `≤ k - 1` new wires.
      have hadd : ∀ (l : Circuit N),
          (∀ g ∈ l, g ∈ C) →
          (∀ g ∈ l, ∃ q ∈ S, q ∈ wireSet g) →
          (circuitWires l ∪ S).card ≤ S.card + (k - 1) * l.length := by
        intro l hlC hhit
        induction l with
        | nil => simp [circuitWires_nil]
        | cons g gs ihg =>
          have h1 := ihg (fun x hx => hlC x (List.mem_cons_of_mem g hx))
            (fun x hx => hhit x (List.mem_cons_of_mem g hx))
          have hcw : circuitWires (g :: gs) ∪ S = wireSet g ∪ (circuitWires gs ∪ S) := by
            ext q; simp only [Finset.mem_union, mem_circuitWires, List.mem_cons]
            constructor
            · rintro (⟨x, rfl | hx, hxq⟩ | hqS)
              · exact Or.inl hxq
              · exact Or.inr (Or.inl ⟨x, hx, hxq⟩)
              · exact Or.inr (Or.inr hqS)
            · rintro (hqg | ⟨x, hx, hxq⟩ | hqS)
              · exact Or.inl ⟨g, Or.inl rfl, hqg⟩
              · exact Or.inl ⟨x, Or.inr hx, hxq⟩
              · exact Or.inr hqS
          rw [hcw]
          obtain ⟨q₀, hq₀S, hq₀g⟩ := hhit g List.mem_cons_self
          have hsub : wireSet g ∪ (circuitWires gs ∪ S) =
              (wireSet g \ {q₀}) ∪ (circuitWires gs ∪ S) := by
            ext q; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
            by_cases hqq : q = q₀
            · subst hqq; simp [hq₀S]
            · simp [hqq]
          rw [hsub]
          have hg_card : (wireSet g \ {q₀}).card ≤ k - 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hq₀g),
              Finset.card_singleton, card_wireSet]
            have := (hG g (hlC g List.mem_cons_self)).2
            omega
          have hu := Finset.card_union_le (wireSet g \ {q₀}) (circuitWires gs ∪ S)
          simp only [List.length_cons]
          have : (k - 1) * (gs.length + 1) = (k - 1) * gs.length + (k - 1) := by ring
          omega
      have hA_in_C : ∀ g ∈ A, g ∈ C := fun g hg =>
        hsubL (Fin.last m) g (List.mem_filter.mp hg).1
      have hA_hit : ∀ g ∈ A, ∃ q ∈ S, q ∈ wireSet g := fun g hg => by
        have hnd : ¬ Disjoint (wireSet g) S := by simpa [A] using (List.mem_filter.mp hg).2
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨q, hqg, hqS⟩; exact ⟨q, hqS, hqg⟩
      have hle := hadd A hA_in_C hA_hit
      have : S.card + (k - 1) * A.length ≤ S.card + (k - 1) * S.card :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ hA_len) _
      have hmul : S.card + (k - 1) * S.card = k * S.card := by
        have : 1 + (k - 1) = k := by omega
        calc S.card + (k - 1) * S.card = (1 + (k - 1)) * S.card := by ring
          _ = k * S.card := by rw [this]
      change (circuitWires A ∪ S).card ≤ k * S.card
      omega
    -- Apply IH to the first `m` layers with target set `S'`.
    obtain ⟨C_cone', C_rest', hC'_sub, hC'_len, hC'_wires, hC'_disj, hC'_mat⟩ :=
      ih (fun r => L r.castSucc) (fun r => hpwL r.castSucc) (fun r => hsubL r.castSucc) S'
    have hdisj_C'A : CircuitsDisjoint C_rest' A := by
      rw [circuitsDisjoint_iff]
      exact hC'_disj.mono_right Finset.subset_union_left
    have hB_disj_S : Disjoint (circuitWires B) S := by
      rw [Finset.disjoint_left]
      intro q hq
      rw [mem_circuitWires] at hq
      rcases hq with ⟨g, hg, hqg⟩
      have hgd : Disjoint (wireSet g) S := by simpa [B] using (List.mem_filter.mp hg).2
      exact Finset.disjoint_left.mp hgd hqg
    refine ⟨C_cone' ++ A, C_rest' ++ B, ?_, ?_, ?_, ?_, ?_⟩
    · intro g hg
      rcases List.mem_append.mp hg with h1 | h2
      · exact hC'_sub g h1
      · exact hsubL (Fin.last m) g (List.mem_filter.mp h2).1
    · rw [List.length_append, hgeom_succ m, mul_add]
      have hstep : C_cone'.length ≤ (k * S.card) * ((k ^ m - 1) / (k - 1)) :=
        hC'_len.trans (Nat.mul_le_mul_right _ hS'_card)
      have hpow_le : k * ((k ^ m - 1) / (k - 1)) + 1 ≤ (k ^ m - 1) / (k - 1) + k ^ m := by
        have hk1 : 0 < k - 1 := by omega
        have hdvd : k - 1 ∣ k ^ m - 1 := by simpa using Nat.sub_dvd_pow_sub_pow k 1 m
        have h1 : 1 ≤ k ^ m := Nat.one_le_pow m k (by omega)
        have heq : (k - 1) * ((k ^ m - 1) / (k - 1)) = k ^ m - 1 :=
          Nat.mul_div_cancel' hdvd
        have hmul_eq : k * ((k ^ m - 1) / (k - 1)) + 1 =
            (k ^ m - 1) / (k - 1) + k ^ m := by
          have : k * ((k ^ m - 1) / (k - 1)) =
              (k ^ m - 1) / (k - 1) + (k - 1) * ((k ^ m - 1) / (k - 1)) := by
            set q := (k ^ m - 1) / (k - 1)
            have hk_eq : k = 1 + (k - 1) := by omega
            conv_lhs => rw [hk_eq]
            ring
          rw [this, heq]; omega
        omega
      calc C_cone'.length + A.length
          ≤ (k * S.card) * ((k ^ m - 1) / (k - 1)) + S.card := Nat.add_le_add hstep hA_len
        _ = S.card * (k * ((k ^ m - 1) / (k - 1)) + 1) := by ring
        _ ≤ S.card * ((k ^ m - 1) / (k - 1) + k ^ m) := Nat.mul_le_mul_left _ hpow_le
        _ = S.card * ((k ^ m - 1) / (k - 1)) + S.card * k ^ m := by ring
    · have hu_eq : circuitWires (C_cone' ++ A) ∪ S = circuitWires C_cone' ∪ S' := by
        rw [circuitWires_append, Finset.union_assoc]
      rw [hu_eq]
      calc (circuitWires C_cone' ∪ S').card ≤ S'.card * k ^ m := hC'_wires
        _ ≤ (k * S.card) * k ^ m := Nat.mul_le_mul_right _ hS'_card
        _ = S.card * k ^ (m + 1) := by rw [pow_succ']; ring
    · rw [circuitWires_append, Finset.disjoint_union_left]
      exact ⟨hC'_disj.mono_right Finset.subset_union_right, hB_disj_S⟩
    · rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map,
        Circuit.matrix_append, hC'_mat, hlast_mat]
      simp only [Circuit.matrix_append]
      have hcomm := circuit_matrix_mul_comm_of_disjoint C_rest' A hdisj_C'A
      calc Circuit.matrix B * Circuit.matrix A * (Circuit.matrix C_rest' * Circuit.matrix C_cone')
          = Circuit.matrix B * (Circuit.matrix A * Circuit.matrix C_rest') *
              Circuit.matrix C_cone' := by group
        _ = Circuit.matrix B * (Circuit.matrix C_rest' * Circuit.matrix A) *
              Circuit.matrix C_cone' := by rw [← hcomm]
        _ = Circuit.matrix B * Circuit.matrix C_rest' *
              (Circuit.matrix A * Circuit.matrix C_cone') := by group

/-- A circuit `C_rest` wire-disjoint from `T` preserves amplitudes' `T`-projections:
if `(C_cone ++ C_rest).eval (ket x) = ket y`, then every basis state `z` with nonzero amplitude in
`C_cone.eval (ket x)` agrees with `y` on every wire `q ∈ T`. -/
theorem lightCone_support_agrees {N : ℕ} (C_cone C_rest : Circuit N)
    (T : Finset (Fin N)) (hdisj : Disjoint (circuitWires C_rest) T)
    (x y : Fin N → Bool)
    (heval : Circuit.eval (C_cone ++ C_rest) (ket x) = ket y) :
    (∃ z : Fin N → Bool, (Circuit.eval C_cone (ket x)).ofLp z ≠ 0) ∧
    ∀ z : Fin N → Bool, (Circuit.eval C_cone (ket x)).ofLp z ≠ 0 → ∀ q ∈ T, z q = y q := by
  have hrest_pres : ∀ (u v : Fin N → Bool),
      (Circuit.matrix C_rest : Matrix _ _ ℂ) v u ≠ 0 → ∀ q ∈ T, v q = u q := by
    clear heval
    induction C_rest with
    | nil =>
      intro u v hne q _
      simp only [Circuit.matrix_nil, OneMemClass.coe_one, Matrix.one_apply, ne_eq,
        ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not] at hne
      rw [hne]
    | cons g gs ih =>
      intro u v hne q hq
      have hdg : Disjoint (wireSet g) T :=
        hdisj.mono_left fun w hw => mem_circuitWires.mpr ⟨g, List.mem_cons_self, hw⟩
      have hdgs : Disjoint (circuitWires gs) T :=
        hdisj.mono_left fun w hw => by
          rw [mem_circuitWires] at hw
          rcases hw with ⟨g', hg', hwg'⟩
          exact mem_circuitWires.mpr ⟨g', List.mem_cons_of_mem g hg', hwg'⟩
      rw [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply] at hne
      obtain ⟨w, _, hwne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have h1 : (Circuit.matrix gs : Matrix _ _ ℂ) v w ≠ 0 := left_ne_zero_of_mul hwne
      have h2 : (g.matrix : Matrix _ _ ℂ) w u ≠ 0 := right_ne_zero_of_mul hwne
      have hv : v q = w q := ih hdgs w v h1 q hq
      have hw : w q = u q := by
        rw [PlacedGate.matrix_apply] at h2
        by_contra hneq
        apply h2
        rw [ite_eq_right]
        intro hall
        apply hneq
        exact hall q fun ⟨i, hi⟩ =>
          Finset.disjoint_left.mp hdg (mem_wireSet.mpr ⟨i, hi⟩) hq
      exact hv.trans hw
  constructor
  · by_contra hall
    push Not at hall
    have hzero : Circuit.eval C_cone (ket x) = 0 := by
      ext z; exact hall z
    have hket0 : (ket y : Qubits N) = 0 := by
      rw [← heval, Circuit.eval_append, hzero, map_zero]
    have h1 := congrArg (fun ψ : Qubits N => ψ.ofLp y) hket0
    simp [ket_apply] at h1
  · intro z hz q hq
    -- Express `C_cone.eval (ket x)` as `(C_rest.eval)⁻¹ (ket y) = U_restᴴ *ᵥ ket y`!
    have hinv : Circuit.eval C_cone (ket x) =
        unitaryEquiv (Circuit.matrix C_rest)⁻¹ (ket y) := by
      rw [← heval, Circuit.eval_append]
      simp only [Circuit.eval, ← unitaryEquiv_mul]
      rw [← mul_assoc, inv_mul_cancel, one_mul]
    rw [hinv, unitaryEquiv_apply] at hz
    have hstar : (((Circuit.matrix C_rest)⁻¹ : unitaryGroup (Fin N → Bool) ℂ) : Matrix _ _ ℂ) =
        ((Circuit.matrix C_rest : unitaryGroup (Fin N → Bool) ℂ).val)ᴴ := by
      let M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := (Circuit.matrix C_rest).val
      let Minv : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := ((Circuit.matrix C_rest)⁻¹).val
      have h1 : Minv * M = 1 := by
        simp [M, Minv]
      have h2 : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (Circuit.matrix C_rest).2
      change Minv = Mᴴ
      calc Minv = Minv * 1 := (Matrix.mul_one Minv).symm
        _ = Minv * (M * Mᴴ) := by rw [h2]
        _ = (Minv * M) * Mᴴ := (Matrix.mul_assoc Minv M Mᴴ).symm
        _ = Mᴴ := by rw [h1, Matrix.one_mul]
    simp only [Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hstar, Matrix.conjTranspose_apply,
      star_ne_zero] at hz
    exact (hrest_pres z y hz q hq).symm


end Papers.arxiv_2607_28402
