/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santiago Cifuentes, "Complexity of
   detecting large coefficients in the Pauli basis", arXiv:2606.19545,
   https://arxiv.org/abs/2606.19545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19545.Defs
public import Papers.arxiv_2606_19545.BasicLemmas
public import Papers.arxiv_2606_19545.GapMWCHardness
public import Papers.arxiv_2606_19545.BQPClosure
public import Papers.arxiv_2606_19545.GaussElim
public import Papers.arxiv_2606_19545.ColumnSample
public import Papers.arxiv_2606_19545.MainReduction
public import Papers.arxiv_2606_19545.FlatEncoding
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Pure-state hardness of `LPC` (Proposition 5.1) and non-vacuity witnesses

This module constructs the pure-state reduction from `λ-GapMWC` to `PureLPC` (`main.tex:703-829`)
by applying the explicit Pauli-flat encoding `flatEncCodes c hc` (`FlatEncoding`) independently to
every auxiliary qubit of `columnSampleCircuit` without discarding any qubits:

* `gapMWC_polyTimeReducible_PureLPC`: for every real `λ > 1`, `λ-GapMWC` polynomial-time reduces
  to `PureLPC`.
* **Proposition 5.1 (`prop:pure-np-hard`, `main.tex:708-829`)**:
  `pure_lpc_in_BQP_implies_NP_subset_BQP` (`PureLPC ∈ PromiseBQP → NP ⊆ BQP`).
* Non-degenerate joint-hypothesis non-vacuity witnesses for `LPC`, `PureLPC`, and `GapMWC (9 / 8)`.
-/

public section

namespace Papers.arxiv_2606_19545

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Finset Matrix
open scoped BigOperators InnerProductSpace

/-! ### Part 1: Wire relabeling on `GateCode` and disjoint encoding blocks -/

/-- Relabel every wire index of a `GateCode` by a function `f : ℕ → ℕ`. -/
def mapGateCodeWires (f : ℕ → ℕ) (g : GateCode) : GateCode :=
  (g.1, f g.2.1, g.2.2.map f)

private theorem GateCode.wellFormed_mapWires {c N : ℕ} (e : Fin c ↪ Fin N) {f : ℕ → ℕ}
    (hf : ∀ j : Fin c, f j.val = (e j).val) {g : GateCode} (hg : g.WellFormed c) :
    (mapGateCodeWires f g).WellFormed N := by
  obtain ⟨_ | _, t, cs⟩ := g
  · obtain ⟨hlen, hnd, hlt⟩ := hg
    have ht : t < c := hlt t (List.mem_cons_self ..)
    have hcs : ∀ x ∈ cs, x < c := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    refine ⟨by simpa [mapGateCodeWires] using hlen, ?_, ?_⟩
    · dsimp only [mapGateCodeWires]
      rw [← List.map_cons]
      have hinj : ∀ x ∈ t :: cs, ∀ y ∈ t :: cs, f x = f y → x = y := by
        intro x hx y hy hxy
        have hx' : x < c := hlt x hx
        have hy' : y < c := hlt y hy
        rw [hf ⟨x, hx'⟩, hf ⟨y, hy'⟩] at hxy
        exact congrArg Fin.val (e.injective (Fin.ext hxy))
      exact hnd.map_on hinj
    · dsimp only [mapGateCodeWires]
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hmem
      · rw [hf ⟨t, ht⟩]; exact (e ⟨t, ht⟩).isLt
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
        rw [hf ⟨x, hcs x hx⟩]; exact (e ⟨x, hcs x hx⟩).isLt
  · obtain ⟨ht, rfl⟩ := hg
    exact ⟨by dsimp only [mapGateCodeWires]; rw [hf ⟨t, ht⟩]; exact (e ⟨t, ht⟩).isLt, rfl⟩

private theorem GateCode.toPlacedGate?_mapWires {c N : ℕ} (e : Fin c ↪ Fin N) {f : ℕ → ℕ}
    (hf : ∀ j : Fin c, f j.val = (e j).val) {g : GateCode} (hg : g.WellFormed c) :
    GateCode.toPlacedGate? N (mapGateCodeWires f g) =
      (GateCode.toPlacedGate? c g).map (PlacedGate.mapWires e) := by
  have key {k : ℕ} (U : Gate k) (A : Fin k ↪ Fin c) (A' : Fin k ↪ Fin N)
      (hA : ∀ i, (A' i : ℕ) = (e (A i) : ℕ)) :
      (⟨k, U, A'⟩ : PlacedGate N) = PlacedGate.mapWires e ⟨k, U, A⟩ := by
    simp only [PlacedGate.mapWires, PlacedGate.mk.injEq, heq_eq_eq, true_and]
    exact Function.Embedding.ext fun i => Fin.ext (hA i)
  match g, hg with
  | (true, t, []), hg =>
    have ht : t < c := hg.1
    have hft : f t < N := by rw [hf ⟨t, ht⟩]; exact (e ⟨t, ht⟩).isLt
    simp only [mapGateCodeWires, GateCode.toPlacedGate?, ht, hft, ↓reduceDIte, Option.map_some,
      List.map_nil, Option.some.injEq]
    exact key _ _ _ fun i => by fin_cases i; exact hf ⟨t, ht⟩
  | (true, t, _ :: _), hg => exact absurd hg.2 (List.cons_ne_nil _ _)
  | (false, t, []), hg =>
    have ht : t < c := hg.2.2 t (List.mem_cons_self ..)
    have hft : f t < N := by rw [hf ⟨t, ht⟩]; exact (e ⟨t, ht⟩).isLt
    simp only [mapGateCodeWires, GateCode.toPlacedGate?, ht, hft, ↓reduceDIte, Option.map_some,
      List.map_nil, Option.some.injEq]
    exact key _ _ _ fun i => by fin_cases i; exact hf ⟨t, ht⟩
  | (false, t, [c₁]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < c := hlt t (by simp)
    have hc₁ : c₁ < c := hlt c₁ (by simp)
    have hne : c₁ ≠ t := by simp at hnd; omega
    have hft : f t < N := by rw [hf ⟨t, ht⟩]; exact (e ⟨t, ht⟩).isLt
    have hfc₁ : f c₁ < N := by rw [hf ⟨c₁, hc₁⟩]; exact (e ⟨c₁, hc₁⟩).isLt
    have hfne : f c₁ ≠ f t := by
      rw [hf ⟨c₁, hc₁⟩, hf ⟨t, ht⟩]
      intro h; exact hne (congrArg Fin.val (e.injective (Fin.ext h)))
    simp only [mapGateCodeWires, GateCode.toPlacedGate?, List.map_cons, List.map_nil,
      dite_eq_left (show c₁ < c ∧ t < c ∧ c₁ ≠ t from ⟨hc₁, ht, hne⟩),
      dite_eq_left (show f c₁ < N ∧ f t < N ∧ f c₁ ≠ f t from ⟨hfc₁, hft, hfne⟩),
      Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i => by fin_cases i <;> [exact hf ⟨c₁, hc₁⟩; exact hf ⟨t, ht⟩]
  | (false, t, [c₁, c₂]), hg =>
    obtain ⟨-, hnd, hlt⟩ := hg
    have ht : t < c := hlt t (by simp)
    have hc₁ : c₁ < c := hlt c₁ (by simp)
    have hc₂ : c₂ < c := hlt c₂ (by simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true] at hnd
    have h12 : c₁ ≠ c₂ := by omega
    have h1t : c₁ ≠ t := by omega
    have h2t : c₂ ≠ t := by omega
    have hft : f t < N := by rw [hf ⟨t, ht⟩]; exact (e ⟨t, ht⟩).isLt
    have hfc₁ : f c₁ < N := by rw [hf ⟨c₁, hc₁⟩]; exact (e ⟨c₁, hc₁⟩).isLt
    have hfc₂ : f c₂ < N := by rw [hf ⟨c₂, hc₂⟩]; exact (e ⟨c₂, hc₂⟩).isLt
    have hf12 : f c₁ ≠ f c₂ := by
      rw [hf ⟨c₁, hc₁⟩, hf ⟨c₂, hc₂⟩]
      intro h; exact h12 (congrArg Fin.val (e.injective (Fin.ext h)))
    have hf1t : f c₁ ≠ f t := by
      rw [hf ⟨c₁, hc₁⟩, hf ⟨t, ht⟩]
      intro h; exact h1t (congrArg Fin.val (e.injective (Fin.ext h)))
    have hf2t : f c₂ ≠ f t := by
      rw [hf ⟨c₂, hc₂⟩, hf ⟨t, ht⟩]
      intro h; exact h2t (congrArg Fin.val (e.injective (Fin.ext h)))
    simp only [mapGateCodeWires, GateCode.toPlacedGate?, List.map_cons, List.map_nil,
      dite_eq_left (show c₁ < c ∧ c₂ < c ∧ t < c ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t from
        ⟨hc₁, hc₂, ht, h12, h1t, h2t⟩),
      dite_eq_left (show f c₁ < N ∧ f c₂ < N ∧ f t < N ∧ f c₁ ≠ f c₂ ∧ f c₁ ≠ f t ∧ f c₂ ≠ f t
        from ⟨hfc₁, hfc₂, hft, hf12, hf1t, hf2t⟩),
      Option.map_some, Option.some.injEq]
    exact key _ _ _ fun i => by
      fin_cases i <;> [exact hf ⟨c₁, hc₁⟩; exact hf ⟨c₂, hc₂⟩; exact hf ⟨t, ht⟩]
  | (false, t, _ :: _ :: _ :: _), hg => exact absurd hg.1 (by simp)

private theorem Circuit.ofCodes_map_mapWires {c N : ℕ} (e : Fin c ↪ Fin N) {f : ℕ → ℕ}
    (hf : ∀ j : Fin c, f j.val = (e j).val) {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.WellFormed c) :
    Circuit.ofCodes N (gs.map (mapGateCodeWires f)) = (Circuit.ofCodes c gs).mapWires e := by
  simp only [Circuit.ofCodes, Circuit.mapWires, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr fun g hg => GateCode.toPlacedGate?_mapWires e hf (hgs g hg)

/-- Wire index for qubit `j < c` of the `u`-th Pauli-flat encoding block (`u < M`) inside an
`(r + M * c)`-qubit register: wire `0` stays in place at `r + u`, while the `c - 1` fresh `|0⟩`
qubits live at `r + M + u * (c - 1) + (j - 1)`. -/
def encWire (r M c u j : ℕ) : ℕ :=
  if j = 0 then r + u else r + M + u * (c - 1) + (j - 1)

private theorem encWire_lt {r M c u j : ℕ} (hc : 1 ≤ c) (hu : u < M) (hj : j < c) :
    encWire r M c u j < r + M * c := by
  unfold encWire
  split_ifs with hj0
  · have h1 : M ≤ M * c := Nat.le_mul_of_pos_right M (by omega)
    omega
  · have h1 : M + M * (c - 1) = M * c := by
      have : 1 + (c - 1) = c := by omega
      calc M + M * (c - 1) = M * (1 + (c - 1)) := by ring
        _ = M * c := by rw [this]
    have h2 : u * (c - 1) + (j - 1) < M * (c - 1) := by
      have h3 : (u + 1) * (c - 1) ≤ M * (c - 1) := Nat.mul_le_mul_right (c - 1) (by omega)
      have h4 : (u + 1) * (c - 1) = u * (c - 1) + (c - 1) := by ring
      omega
    omega

private theorem encWire_inj {r M c : ℕ} (hc : 1 ≤ c) {u₁ u₂ j₁ j₂ : ℕ}
    (hu₁ : u₁ < M) (hu₂ : u₂ < M) (hj₁ : j₁ < c) (hj₂ : j₂ < c)
    (heq : encWire r M c u₁ j₁ = encWire r M c u₂ j₂) : u₁ = u₂ ∧ j₁ = j₂ := by
  unfold encWire at heq
  split_ifs at heq with h1 h2 h2
  · exact ⟨by omega, by omega⟩
  · omega
  · omega
  · have hsub : u₁ * (c - 1) + (j₁ - 1) = u₂ * (c - 1) + (j₂ - 1) := by omega
    have hpos : 0 < c - 1 := by omega
    have hdiv : ((j₁ - 1) + u₁ * (c - 1)) / (c - 1) = ((j₂ - 1) + u₂ * (c - 1)) / (c - 1) := by
      have : (j₁ - 1) + u₁ * (c - 1) = (j₂ - 1) + u₂ * (c - 1) := by omega
      exact congrArg (· / (c - 1)) this
    rw [Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt (by omega : j₁ - 1 < c - 1),
      Nat.div_eq_of_lt (by omega : j₂ - 1 < c - 1)] at hdiv
    have hu : u₁ = u₂ := by omega
    subst hu
    exact ⟨rfl, by omega⟩

/-- Embedding `Fin c ↪ Fin (r + M * c)` of the `u`-th Pauli-flat encoding block. -/
private def encBlockEmb (r M c : ℕ) (hc : 1 ≤ c) (u : Fin M) : Fin c ↪ Fin (r + M * c) where
  toFun j := ⟨encWire r M c u.val j.val, encWire_lt hc u.isLt j.isLt⟩
  inj' j₁ j₂ h := Fin.ext (encWire_inj hc u.isLt u.isLt j₁.isLt j₂.isLt (congrArg Fin.val h)).2

@[simp] private theorem encBlockEmb_apply_val (r M c : ℕ) (hc : 1 ≤ c) (u : Fin M) (j : Fin c) :
    (encBlockEmb r M c hc u j).val = encWire r M c u.val j.val := rfl

private theorem encBlockEmb_disjoint {r M c : ℕ} (hc : 1 ≤ c) {u₁ u₂ : Fin M} (hne : u₁ ≠ u₂)
    (j₁ j₂ : Fin c) : encBlockEmb r M c hc u₁ j₁ ≠ encBlockEmb r M c hc u₂ j₂ := fun h =>
  hne (Fin.ext (encWire_inj hc u₁.isLt u₂.isLt j₁.isLt j₂.isLt (congrArg Fin.val h)).1)

/-- Decomposition of the pure-state register `Fin (r + M * c)` into the `r`-qubit output register
and `M` disjoint `c`-qubit encoding blocks. -/
private def pureRegisterEquiv (r M c : ℕ) (hc : 1 ≤ c) :
    (Fin r ⊕ (Fin M × Fin c)) ≃ Fin (r + M * c) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr (u, j) => encBlockEmb r M c hc u j
  invFun p :=
    if h1 : p.val < r then .inl ⟨p.val, h1⟩
    else if h2 : p.val < r + M then .inr (⟨p.val - r, by omega⟩, ⟨0, by omega⟩)
    else
      have hc1 : 0 < c - 1 := by
        by_contra h0
        have : c = 1 := by omega
        subst this; simp at p; omega
      have hrem : p.val - (r + M) < M * (c - 1) := by
        have hsum : M + M * (c - 1) = M * c := by
          have : 1 + (c - 1) = c := by omega
          calc M + M * (c - 1) = M * (1 + (c - 1)) := by ring
            _ = M * c := by rw [this]
        omega
      .inr (⟨(p.val - (r + M)) / (c - 1), (Nat.div_lt_iff_lt_mul hc1).mpr hrem⟩,
        ⟨(p.val - (r + M)) % (c - 1) + 1, by
          have := Nat.mod_lt (p.val - (r + M)) hc1; omega⟩)
  left_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr p =>
      rcases p with ⟨u, j⟩
      dsimp only
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        have h1 : ¬((encBlockEmb r M c hc u j).val < r) := by
          rw [encBlockEmb_apply_val]; simp [encWire, hj]
        have h2 : (encBlockEmb r M c hc u j).val < r + M := by
          rw [encBlockEmb_apply_val]; simp [encWire, hj]
        rw [dite_eq_right h1, dite_eq_left h2]
        congr 1; ext
        · dsimp only; rw [encBlockEmb_apply_val]; simp [encWire, hj]
        · exact hj.symm
      · have h1 : ¬((encBlockEmb r M c hc u j).val < r) := by
          rw [encBlockEmb_apply_val]; unfold encWire; rw [ite_eq_right hj]; omega
        have h2 : ¬((encBlockEmb r M c hc u j).val < r + M) := by
          rw [encBlockEmb_apply_val]; unfold encWire; rw [ite_eq_right hj]; omega
        rw [dite_eq_right h1, dite_eq_right h2]
        have hval : (encBlockEmb r M c hc u j).val - (r + M) =
            (j.val - 1) + u.val * (c - 1) := by
          rw [encBlockEmb_apply_val]; unfold encWire; rw [ite_eq_right hj]; omega
        have hc1 : 0 < c - 1 := by omega
        have hmod : j.val - 1 < c - 1 := by omega
        congr 1; ext
        · dsimp only
          rw [hval, Nat.add_mul_div_right _ _ hc1, Nat.div_eq_of_lt hmod, zero_add]
        · dsimp only
          rw [hval, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hmod]
          omega
  right_inv p := by
    dsimp only
    split_ifs with h1 h2
    · rfl
    · apply Fin.ext
      rw [encBlockEmb_apply_val]; simp [encWire]; omega
    · have hc1 : 0 < c - 1 := by
        by_contra h0
        have : c = 1 := by omega
        subst this; simp at p; omega
      apply Fin.ext
      rw [encBlockEmb_apply_val]
      unfold encWire
      dsimp only
      rw [ite_eq_right (by omega : ¬((p.val - (r + M)) % (c - 1) + 1 = 0))]
      have hdm := Nat.div_add_mod (p.val - (r + M)) (c - 1)
      have hcomm : (p.val - (r + M)) / (c - 1) * (c - 1) =
          (c - 1) * ((p.val - (r + M)) / (c - 1)) := Nat.mul_comm _ _
      omega

/-! ### Part 2: Pure-state circuit `pureSampleCircuit` and Pauli expectation decomposition -/

/-- Gate list of the pure-state reduction (`main.tex:726-749`): prepares `columnSampleCircuit` on
wires `0 .. r + (k * d + d) - 1`, then applies `flatGs` independently to every auxiliary qubit
block `u < k * d + d`. -/
def pureSampleGates (flatGs : List GateCode) (rows : List (List Bool)) (m d k c : ℕ) :
    List GateCode :=
  let r := rows.length
  let M := k * d + d
  hadamardCodes r (k * d) ++ columnSampleClassicalCodes rows m d k ++
    (List.range M).flatMap fun u => flatGs.map (mapGateCodeWires (encWire r M c u))

/-- Pure-state preparation circuit (`auxQubits = 0`) preparing `|Ψ_{G, t}⟩` (`main.tex:742-749`). -/
abbrev pureSampleCircuit (flatGs : List GateCode) (rows : List (List Bool)) (m d k c : ℕ) :
    StatePrepCircuit where
  outQubits := rows.length + (k * d + d) * c
  auxQubits := 0
  gates := pureSampleGates flatGs rows m d k c

private theorem wellFormed_pureSampleCircuit {flatGs : List GateCode} {rows : List (List Bool)}
    {m d k c : ℕ} (hd : 0 < d) (hc : 1 ≤ c) (hflat : ∀ g ∈ flatGs, g.WellFormed c) :
    (pureSampleCircuit flatGs rows m d k c).WellFormed := by
  rw [StatePrepCircuit.wellFormed_iff]
  have hM : rows.length + (k * d + d) ≤ rows.length + (k * d + d) * c := by
    have := Nat.le_mul_of_pos_right (k * d + d) hc
    omega
  have hbase_wf : ∀ g ∈ (columnSampleCircuit rows m d k).gates,
      g.WellFormed (rows.length + (k * d + d)) :=
    (StatePrepCircuit.wellFormed_iff _).mp (wellFormed_columnSampleCircuit hd)
  intro g hg
  change GateCode.WellFormed (rows.length + (k * d + d) * c) g
  simp only [pureSampleGates, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map] at hg
  rcases hg with (hg | hg) | ⟨u, hu, g₀, hg₀, rfl⟩
  · exact ((hbase_wf g (List.mem_append_left _ hg)).shift
      (N := rows.length + (k * d + d) * c) (o := 0) (by rw [zero_add]; exact hM)) |>
      fun h => by simpa [GateCode.shift_zero] using h
  · exact ((hbase_wf g (List.mem_append_right _ hg)).shift
      (N := rows.length + (k * d + d) * c) (o := 0) (by rw [zero_add]; exact hM)) |>
      fun h => by simpa [GateCode.shift_zero] using h
  · exact GateCode.wellFormed_mapWires (encBlockEmb rows.length (k * d + d) c hc ⟨u, hu⟩)
      (fun _ => rfl) (hflat g₀ hg₀)

/-- Exact amplitudes of the pure state vector prepared by `pureSampleCircuit`. -/
private theorem pureSampleCircuit_pureVec_apply {flatGs : List GateCode} {rows : List (List Bool)}
    {m d k c : ℕ} (hd : 0 < d) (hmN : m ≤ 2 ^ d) (hc : 1 ≤ c)
    (hflat : ∀ g ∈ flatGs, g.WellFormed c)
    (w : Fin (rows.length + (k * d + d) * c) → Bool) :
    let r := rows.length
    let M := k * d + d
    let ψ (b : Bool) : Qubits c := Circuit.run (Circuit.ofCodes c flatGs) (flatInput c b)
    (pureSampleCircuit flatGs rows m d k c).pureVec.ofLp w =
      ∑ s : Fin (k * d) → Bool,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d) *
        (if (fun i : Fin r => w ⟨i.val, by omega⟩) = sampleColSum rows m d k s then 1 else 0) *
        ∏ u : Fin M, (ψ (padAuxZeros d k s u)).ofLp (w ∘ encBlockEmb r M c hc u) := by
  intro r M ψ
  have hM : r + M ≤ r + M * c := by
    have := Nat.le_mul_of_pos_right M hc; omega
  let e0 : Fin (r + M) ↪ Fin (r + M * c) := blockEmb 0 (by omega)
  let baseGs := hadamardCodes r (k * d) ++ columnSampleClassicalCodes rows m d k
  let encGs := (List.range M).flatMap fun u => flatGs.map (mapGateCodeWires (encWire r M c u))
  have hbase_wf : ∀ g ∈ baseGs, g.WellFormed (r + M) :=
    (StatePrepCircuit.wellFormed_iff _).mp (wellFormed_columnSampleCircuit hd)
  -- Step 1: evaluate `baseGs` on `|0^{r + M*c}⟩` via `Circuit.ofCodes_map_shift` at `o = 0`.
  have hbase_codes : Circuit.ofCodes (r + M * c) baseGs =
      (Circuit.ofCodes (r + M) baseGs).mapWires e0 := by
    have hmap : baseGs = baseGs.map (GateCode.shift 0) := by
      rw [List.map_congr_left fun g _ => GateCode.shift_zero g, List.map_id']
    conv_lhs => rw [hmap]
    exact Circuit.ofCodes_map_shift (o := 0) (by omega) hbase_wf
  have hbase_eval :
      Circuit.eval (Circuit.ofCodes (r + M * c) baseGs) (ket (fun _ => false)) =
        ∑ s : Fin (k * d) → Bool,
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d) •
            ket (glue e0 ((splitRegisterEquiv r M).symm
              (sampleColSum rows m d k s, padAuxZeros d k s)) (fun _ => false)) := by
    ext y
    rw [Circuit.eval_ket_apply, hbase_codes, Circuit.matrix_mapWires, WithLp.ofLp_sum,
      Finset.sum_apply]
    have hcomp : (fun _ : Fin (r + M * c) => false) ∘ e0 = fun _ => false := rfl
    rw [hcomp, ← Circuit.eval_ket_apply]
    have hpure : Circuit.eval (Circuit.ofCodes (r + M) baseGs) (ket (fun _ => false)) =
        (columnSampleCircuit rows m d k).pureVec := by
      rw [StatePrepCircuit.pureVec_eq]; rfl
    rw [hpure, columnSampleCircuit_pureVec_eq hd hmN, WithLp.ofLp_sum, Finset.sum_apply]
    by_cases hag : AgreeOff e0 y (fun _ => false)
    · rw [ite_eq_left hag]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
      congr 1
      have hiff : y ∘ e0 = (splitRegisterEquiv r M).symm
            (sampleColSum rows m d k s, padAuxZeros d k s) ↔
          y = glue e0 ((splitRegisterEquiv r M).symm
            (sampleColSum rows m d k s, padAuxZeros d k s)) (fun _ => false) :=
        ⟨fun h => by rw [← h, glue_comp_of_agreeOff hag], fun h => by rw [h, glue_comp]⟩
      exact if_congr hiff rfl rfl
    · rw [ite_eq_right hag]
      symm
      refine Finset.sum_eq_zero fun s _ => ?_
      have hne : y ≠ glue e0 ((splitRegisterEquiv r M).symm
          (sampleColSum rows m d k s, padAuxZeros d k s)) (fun _ => false) :=
        fun h => hag (h ▸ agreeOff_glue e0 _ _)
      simp [ket_apply, hne]
  -- Step 2: identify `Circuit.ofCodes (r + M * c) encGs` with
  -- `L.flatMap (Circuit.mapWires · C_flat)`.
  let L : List (Fin c ↪ Fin (r + M * c)) := (List.finRange M).map (encBlockEmb r M c hc)
  have hrange : List.range M = (List.finRange M).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  have henc_codes : Circuit.ofCodes (r + M * c) encGs =
      L.flatMap (Circuit.mapWires · (Circuit.ofCodes c flatGs)) := by
    dsimp only [encGs, L]
    rw [Circuit.ofCodes_flatMap, List.flatMap_map, hrange, List.flatMap_map]
    refine List.flatMap_congr fun u _ => ?_
    exact Circuit.ofCodes_map_mapWires (encBlockEmb r M c hc u) (fun _ => rfl) hflat
  have hL_pair : L.Pairwise fun e e' => ∀ i i', e i ≠ e' i' := by
    dsimp only [L]
    rw [List.pairwise_map]
    exact (List.nodup_finRange M).imp fun hne i i' => encBlockEmb_disjoint hc hne i i'
  -- Step 3: apply `encGs` to `hbase_eval` via `Circuit.matrix_flatMap_mapWires`.
  rw [StatePrepCircuit.pureVec_eq]
  change (Circuit.eval (Circuit.ofCodes (r + M * c) (baseGs ++ encGs))
    (ket (fun _ => false))).ofLp w = _
  rw [Circuit.ofCodes_append, Circuit.eval_append, hbase_eval, map_sum, WithLp.ofLp_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Circuit.eval_ket_apply,
    henc_codes, Circuit.matrix_flatMap_mapWires _ L hL_pair, mul_assoc]
  congr 1
  let X := glue e0 ((splitRegisterEquiv r M).symm
    (sampleColSum rows m d k s, padAuxZeros d k s)) (fun _ => false)
  have hX_off : (∀ j : Fin (r + M * c), (∀ e ∈ L, ∀ i : Fin c, e i ≠ j) → w j = X j) ↔
      (fun i : Fin r => w ⟨i.val, by omega⟩) = sampleColSum rows m d k s := by
    constructor
    · intro hall
      funext i
      have hnot : ∀ e ∈ L, ∀ j : Fin c, e j ≠ ⟨i.val, by omega⟩ := by
        intro e he j hj
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp he
        have hv := congrArg Fin.val hj
        rw [encBlockEmb_apply_val] at hv
        unfold encWire at hv
        dsimp only at hv
        have hi_lt : i.val < r := i.isLt
        split_ifs at hv <;> omega
      rw [hall ⟨i.val, by omega⟩ hnot]
      have he0 : (⟨i.val, by omega⟩ : Fin (r + M * c)) = e0 (Fin.castAdd M i) :=
        Fin.ext (by simp [e0, blockEmb])
      dsimp only [X]
      rw [he0, glue_apply_emb, splitRegisterEquiv_symm_castAdd]
    · intro hEq j hj
      by_cases hjr : j.val < r
      · have hji := congrFun hEq ⟨j.val, hjr⟩
        have he0 : j = e0 (Fin.castAdd M ⟨j.val, hjr⟩) := Fin.ext (by simp [e0, blockEmb])
        dsimp only [X]
        rw [he0, glue_apply_emb, splitRegisterEquiv_symm_castAdd]
        exact hji
      · exfalso
        -- Every wire `j ≥ r` lies in `encBlockEmb u` for some `u : Fin M`.
        have hpre := (pureRegisterEquiv r M c hc).apply_symm_apply j
        cases hinv : (pureRegisterEquiv r M c hc).symm j with
        | inl i =>
          rw [hinv] at hpre
          have := congrArg Fin.val hpre
          dsimp only [pureRegisterEquiv, Equiv.coe_fn_mk] at this
          omega
        | inr p =>
          rw [hinv] at hpre
          exact hj (encBlockEmb r M c hc p.1)
            (List.mem_map.mpr ⟨p.1, List.mem_finRange _, rfl⟩) p.2 hpre
  have hX_block (u : Fin M) : X ∘ encBlockEmb r M c hc u = flatInput c (padAuxZeros d k s u) := by
    funext j
    dsimp only [Function.comp_apply, X]
    rw [flatInput_apply]
    by_cases hj : j.val = 0
    · rw [ite_eq_left hj]
      have he0 : encBlockEmb r M c hc u j = e0 (Fin.natAdd r u) := by
        apply Fin.ext
        rw [encBlockEmb_apply_val, blockEmb_apply_val]
        simp [encWire, hj]
      rw [he0, glue_apply_emb, splitRegisterEquiv_symm_natAdd]
    · rw [ite_eq_right hj]
      refine glue_of_not _ _ _ fun q hq => ?_
      have hv := congrArg Fin.val hq
      rw [encBlockEmb_apply_val, blockEmb_apply_val] at hv
      unfold encWire at hv
      rw [ite_eq_right hj] at hv
      omega
  by_cases hcond : (fun i : Fin r => w ⟨i.val, by omega⟩) = sampleColSum rows m d k s
  · rw [ite_eq_left (hX_off.mpr hcond), ite_eq_left hcond, one_mul]
    dsimp only [L]
    rw [List.map_map]
    have hprod : ((List.finRange M).map fun u : Fin M =>
        (Circuit.matrix (Circuit.ofCodes c flatGs) : Matrix _ _ ℂ)
          (w ∘ encBlockEmb r M c hc u) (X ∘ encBlockEmb r M c hc u)).prod =
        ∏ u : Fin M, (ψ (padAuxZeros d k s u)).ofLp (w ∘ encBlockEmb r M c hc u) := by
      rw [← List.prod_toFinset _ (List.nodup_finRange M)]
      have huniv : (List.finRange M).toFinset = Finset.univ := by
        ext u; simp
      rw [huniv]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [hX_block u, ← Circuit.eval_ket_apply]
      rfl
    exact hprod
  · rw [ite_eq_right (fun h => hcond (hX_off.mp h)), ite_eq_right hcond, zero_mul]

/-- Exact Pauli expectation decomposition of `pureSampleCircuit` (`main.tex:776-784`). -/
private theorem pureSampleCircuit_pauliExpect_eq {flatGs : List GateCode} {rows : List (List Bool)}
    {m d k c : ℕ} (hd : 0 < d) (hmN : m ≤ 2 ^ d) (hc : 1 ≤ c)
    (hflat : ∀ g ∈ flatGs, g.WellFormed c)
    (P : PauliString (rows.length + (k * d + d) * c)) :
    let r := rows.length
    let M := k * d + d
    let P_A : PauliString r := fun i => P ⟨i.val, by omega⟩
    let P_blk (u : Fin M) : PauliString c := fun j => P (encBlockEmb r M c hc u j)
    let ψ (b : Bool) : Qubits c := Circuit.run (Circuit.ofCodes c flatGs) (flatInput c b)
    pauliExpect P (pureSampleCircuit flatGs rows m d k c).preparedState =
      (((2 ^ (k * d) : ℕ) : ℝ)⁻¹ : ℂ) *
      ∑ s' : Fin (k * d) → Bool, ∑ s : Fin (k * d) → Bool,
        pauliMatrix P_A (sampleColSum rows m d k s') (sampleColSum rows m d k s) *
        ∏ u : Fin M, ⟪ψ (padAuxZeros d k s' u),
          Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (P_blk u))
            (ψ (padAuxZeros d k s u))⟫_ℂ := by
  intro r M P_A P_blk ψ
  rw [StatePrepCircuit.pauliExpect_preparedState_eq_inner (pureSampleCircuit flatGs rows m d k c) P]
  have hext : StatePrepCircuit.extendPauliIdentity P 0 = P := by
    funext i; simp [StatePrepCircuit.extendPauliIdentity_apply]
  change ⟪(pureSampleCircuit flatGs rows m d k c).pureVec,
    Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (StatePrepCircuit.extendPauliIdentity P 0))
      (pureSampleCircuit flatGs rows m d k c).pureVec⟫_ℂ = _
  rw [hext, EuclideanSpace.inner_eq_star_dotProduct]
  change (Matrix.mulVec (pauliMatrix P) (pureSampleCircuit flatGs rows m d k c).pureVec.ofLp) ⬝ᵥ
    star (pureSampleCircuit flatGs rows m d k c).pureVec.ofLp = _
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.sum_mul]
  let eReg := pureRegisterEquiv r M c hc
  let eState : ((Fin r → Bool) × (Fin M → Fin c → Bool)) ≃ (Fin (r + M * c) → Bool) :=
    { toFun := fun p q =>
        match eReg.symm q with
        | .inl i => p.1 i
        | .inr (u, j) => p.2 u j
      invFun := fun w => (fun i => w ⟨i.val, by omega⟩, fun u j => w (encBlockEmb r M c hc u j))
      left_inv := fun ⟨a, b⟩ => Prod.ext
        (funext fun i => by
          dsimp only
          have h1 : eReg.symm ⟨i.val, by omega⟩ = .inl i := eReg.symm_apply_apply (.inl i)
          rw [h1])
        (funext fun u => funext fun j => by
          dsimp only
          have h2 : eReg.symm (encBlockEmb r M c hc u j) = .inr (u, j) :=
            eReg.symm_apply_apply (.inr (u, j))
          rw [h2])
      right_inv := fun w => by
        funext q
        dsimp only
        cases h : eReg.symm q with
        | inl i =>
          have hq : q = ⟨i.val, by omega⟩ := (eReg.apply_symm_apply q).symm.trans (congrArg eReg h)
          rw [hq]
        | inr p =>
          have hq : q = encBlockEmb r M c hc p.1 p.2 :=
            (eReg.apply_symm_apply q).symm.trans (congrArg eReg h)
          rw [hq] }
  have hPmat (a' a : Fin r → Bool) (b' b : Fin M → Fin c → Bool) :
      pauliMatrix P (eState (a', b')) (eState (a, b)) =
        pauliMatrix P_A a' a * ∏ u : Fin M, pauliMatrix (P_blk u) (b' u) (b u) := by
    rw [pauliMatrix_apply, pauliMatrix_apply]
    simp_rw [pauliMatrix_apply]
    rw [← Fintype.prod_equiv eReg _ _ fun _ => rfl, Fintype.prod_sum_type,
      Fintype.prod_prod_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [eState, Equiv.coe_fn_mk, P_A]
      rw [eReg.symm_apply_apply (.inl i)]
      rfl
    · refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun j _ => ?_
      dsimp only [eState, Equiv.coe_fn_mk, P_blk]
      rw [eReg.symm_apply_apply (.inr (u, j))]
      rfl
  have hamp (a : Fin r → Bool) (b : Fin M → Fin c → Bool) :
      (pureSampleCircuit flatGs rows m d k c).pureVec.ofLp (eState (a, b)) =
        ∑ s : Fin (k * d) → Bool,
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d) *
          (if a = sampleColSum rows m d k s then 1 else 0) *
          ∏ u : Fin M, (ψ (padAuxZeros d k s u)).ofLp (b u) := by
    rw [pureSampleCircuit_pureVec_apply hd hmN hc hflat]
    refine Finset.sum_congr rfl fun s _ => ?_
    have ha : (fun i : Fin r => eState (a, b) ⟨i.val, by omega⟩) = a := by
      funext i; exact congrFun (congrArg Prod.fst (eState.left_inv (a, b))) i
    have hb (u : Fin M) : eState (a, b) ∘ encBlockEmb r M c hc u = b u := by
      funext j; exact congrFun (congrFun (congrArg Prod.snd (eState.left_inv (a, b))) u) j
    rw [ha]
    congr 1
    exact Finset.prod_congr rfl fun u _ => by rw [hb u]
  have hamp_mul :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d) * star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d)) =
        (((2 ^ (k * d) : ℕ) : ℝ)⁻¹ : ℂ) := by
    have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
        (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [star_pow, ← mul_pow, h1, ← Complex.ofReal_pow, inv_pow]
    norm_cast
  -- Reindex outer `w', w` via `eState` and swap sums with `s', s`.
  rw [← Fintype.sum_equiv eState _ _ fun _ => rfl]
  have hinner_re (p' : (Fin r → Bool) × (Fin M → Fin c → Bool)) :
      (∑ w : Fin (r + M * c) → Bool,
        pauliMatrix P (eState p') w *
          (pureSampleCircuit flatGs rows m d k c).pureVec.ofLp w *
          star ((pureSampleCircuit flatGs rows m d k c).pureVec.ofLp (eState p'))) =
      ∑ p : (Fin r → Bool) × (Fin M → Fin c → Bool),
        pauliMatrix P (eState p') (eState p) *
          (pureSampleCircuit flatGs rows m d k c).pureVec.ofLp (eState p) *
          star ((pureSampleCircuit flatGs rows m d k c).pureVec.ofLp (eState p')) :=
    (Fintype.sum_equiv eState _ _ fun _ => rfl).symm
  let F (a' a : Fin r → Bool) (b' b : Fin M → Fin c → Bool) (s' s : Fin (k * d) → Bool) : ℂ :=
    pauliMatrix P_A a' a * (∏ u : Fin M, pauliMatrix (P_blk u) (b' u) (b u)) *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d) *
        (if a = sampleColSum rows m d k s then 1 else 0) *
        ∏ u : Fin M, (ψ (padAuxZeros d k s u)).ofLp (b u)) *
      star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d) *
        (if a' = sampleColSum rows m d k s' then 1 else 0) *
        ∏ u : Fin M, (ψ (padAuxZeros d k s' u)).ofLp (b' u))
  have hstep_re :
      (∑ p' : (Fin r → Bool) × (Fin M → Fin c → Bool),
        ∑ w : Fin (r + M * c) → Bool,
          pauliMatrix P (eState p') w *
            (pureSampleCircuit flatGs rows m d k c).pureVec.ofLp w *
            star ((pureSampleCircuit flatGs rows m d k c).pureVec.ofLp (eState p'))) =
      ∑ a' : Fin r → Bool, ∑ b' : Fin M → Fin c → Bool,
        ∑ a : Fin r → Bool, ∑ b : Fin M → Fin c → Bool,
          ∑ s' : Fin (k * d) → Bool, ∑ s : Fin (k * d) → Bool, F a' a b' b s' s := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [hinner_re (a', b'), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hPmat a' a b' b, hamp a b, hamp a' b', star_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rfl
  have hswap1 :
      (∑ a' : Fin r → Bool, ∑ b' : Fin M → Fin c → Bool,
        ∑ a : Fin r → Bool, ∑ b : Fin M → Fin c → Bool,
          ∑ s' : Fin (k * d) → Bool, ∑ s : Fin (k * d) → Bool, F a' a b' b s' s) =
      ∑ s' : Fin (k * d) → Bool, ∑ s : Fin (k * d) → Bool,
        ∑ a' : Fin r → Bool, ∑ a : Fin r → Bool,
          ∑ b' : Fin M → Fin c → Bool, ∑ b : Fin M → Fin c → Bool, F a' a b' b s' s := by
    let e : (((Fin r → Bool) × (Fin M → Fin c → Bool)) ×
        ((Fin r → Bool) × (Fin M → Fin c → Bool))) ×
        ((Fin (k * d) → Bool) × (Fin (k * d) → Bool)) ≃
      ((Fin (k * d) → Bool) × (Fin (k * d) → Bool)) ×
        (((Fin r → Bool) × (Fin r → Bool)) ×
        ((Fin M → Fin c → Bool) × (Fin M → Fin c → Bool))) :=
      { toFun := fun (((a', b'), (a, b)), (s', s)) => ((s', s), ((a', a), (b', b)))
        invFun := fun ((s', s), ((a', a), (b', b))) => (((a', b'), (a, b)), (s', s))
        left_inv := fun (((_, _), (_, _)), (_, _)) => rfl
        right_inv := fun ((_, _), ((_, _), (_, _))) => rfl }
    simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv e
      (fun x => F x.1.1.1 x.1.2.1 x.1.1.2 x.1.2.2 x.2.1 x.2.2)
      (fun y => F y.2.1.1 y.2.1.2 y.2.2.1 y.2.2.2 y.1.1 y.1.2)
      (fun (((_, _), (_, _)), (_, _)) => rfl)
  rw [hstep_re, hswap1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  -- Collapse `a'` and `a` to `sampleColSum s'` and `sampleColSum s`.
  rw [Finset.sum_eq_single (sampleColSum rows m d k s')]
  · rw [Finset.sum_eq_single (sampleColSum rows m d k s)]
    · -- Now sum over `b'` and `b` factors as product over `u : Fin M`!
      have hfactor (b' b : Fin M → Fin c → Bool) :
          F (sampleColSum rows m d k s') (sampleColSum rows m d k s) b' b s' s =
          (((2 ^ (k * d) : ℕ) : ℝ)⁻¹ : ℂ) *
            pauliMatrix P_A (sampleColSum rows m d k s') (sampleColSum rows m d k s) *
            ∏ u : Fin M,
              (pauliMatrix (P_blk u) (b' u) (b u) *
                (ψ (padAuxZeros d k s u)).ofLp (b u) *
                star ((ψ (padAuxZeros d k s' u)).ofLp (b' u))) := by
        dsimp only [F]
        simp only [ite_true, mul_one, star_mul', star_prod, Finset.prod_mul_distrib]
        linear_combination
          (pauliMatrix P_A (sampleColSum rows m d k s') (sampleColSum rows m d k s) *
            (∏ u : Fin M, pauliMatrix (P_blk u) (b' u) (b u)) *
            (∏ u : Fin M, (ψ (padAuxZeros d k s u)).ofLp (b u)) *
            (∏ u : Fin M, star ((ψ (padAuxZeros d k s' u)).ofLp (b' u)))) * hamp_mul
      simp_rw [hfactor, ← Finset.mul_sum]
      rw [mul_assoc]
      congr 2
      -- Factor `∑ b', ∑ b, ∏ u, g u (b' u) (b u) = ∏ u, ∑ x', ∑ x, g u x' x`.
      have hprod_sum :
          (∑ b' : Fin M → Fin c → Bool, ∑ b : Fin M → Fin c → Bool,
            ∏ u : Fin M,
              (pauliMatrix (P_blk u) (b' u) (b u) *
                (ψ (padAuxZeros d k s u)).ofLp (b u) *
                star ((ψ (padAuxZeros d k s' u)).ofLp (b' u)))) =
          ∏ u : Fin M,
            (∑ x' : Fin c → Bool, ∑ x : Fin c → Bool,
              pauliMatrix (P_blk u) x' x *
                (ψ (padAuxZeros d k s u)).ofLp x *
                star ((ψ (padAuxZeros d k s' u)).ofLp x')) := by
        have h1 (b' : Fin M → Fin c → Bool) :
            (∑ b : Fin M → Fin c → Bool,
              ∏ u : Fin M,
                (pauliMatrix (P_blk u) (b' u) (b u) *
                  (ψ (padAuxZeros d k s u)).ofLp (b u) *
                  star ((ψ (padAuxZeros d k s' u)).ofLp (b' u)))) =
            ∏ u : Fin M, ∑ x : Fin c → Bool,
              (pauliMatrix (P_blk u) (b' u) x *
                (ψ (padAuxZeros d k s u)).ofLp x *
                star ((ψ (padAuxZeros d k s' u)).ofLp (b' u))) :=
          (Fintype.prod_sum fun u x =>
            pauliMatrix (P_blk u) (b' u) x *
              (ψ (padAuxZeros d k s u)).ofLp x *
              star ((ψ (padAuxZeros d k s' u)).ofLp (b' u))).symm
        simp_rw [h1]
        exact (Fintype.prod_sum fun u x' => ∑ x : Fin c → Bool,
          pauliMatrix (P_blk u) x' x *
            (ψ (padAuxZeros d k s u)).ofLp x *
            star ((ψ (padAuxZeros d k s' u)).ofLp x')).symm
      rw [hprod_sum]
      refine Finset.prod_congr rfl fun u _ => ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change _ = (Matrix.mulVec (pauliMatrix (P_blk u)) (ψ (padAuxZeros d k s u)).ofLp) ⬝ᵥ
        star (ψ (padAuxZeros d k s' u)).ofLp
      simp [dotProduct, Matrix.mulVec, Finset.sum_mul]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun b _ => ?_
      simp [F, ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b' _ =>
      Finset.sum_eq_zero fun b _ => ?_
    simp [F, ha']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- If `P` acts as the identity on all encoded auxiliary blocks, its expectation on
`pureSampleCircuit` equals its expectation on `columnSampleCircuit` (`main.tex:751-762`). -/
private theorem pureSampleCircuit_pauliExpect_trivial {flatGs : List GateCode}
    {rows : List (List Bool)} {m d k c : ℕ} (hd : 0 < d) (hmN : m ≤ 2 ^ d) (hc : 1 ≤ c)
    (hflat : ∀ g ∈ flatGs, g.WellFormed c)
    (P : PauliString (rows.length + (k * d + d) * c))
    (hB : ∀ u : Fin (k * d + d),
      (fun j : Fin c => P (encBlockEmb rows.length (k * d + d) c hc u j)) = pauliIdentity c) :
    pauliExpect P (pureSampleCircuit flatGs rows m d k c).preparedState =
      pauliExpect (fun i : Fin rows.length => P ⟨i.val, by omega⟩)
        (columnSampleCircuit rows m d k).preparedState := by
  let r := rows.length
  let M := k * d + d
  let P_A : PauliString r := fun i => P ⟨i.val, by omega⟩
  let ψ (b : Bool) : Qubits c := Circuit.run (Circuit.ofCodes c flatGs) (flatInput c b)
  rw [pureSampleCircuit_pauliExpect_eq hd hmN hc hflat P]
  have hinner_id (b' b : Bool) : ⟪ψ b', ψ b⟫_ℂ = if b' = b then 1 else 0 := by
    dsimp only [ψ, Circuit.run]
    rw [LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    have hket : (ket (flatInput c b)).ofLp ⬝ᵥ star (ket (flatInput c b')).ofLp =
        if flatInput c b' = flatInput c b then 1 else 0 := by
      simp only [dotProduct, ket_apply, Pi.star_apply, apply_ite star, star_one, star_zero,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hket]
    have hiff : flatInput c b' = flatInput c b ↔ b' = b := by
      constructor
      · intro h
        have h0 := congrFun h ⟨0, by omega⟩
        simpa [flatInput_apply] using h0
      · rintro rfl; rfl
    exact if_congr hiff rfl rfl
  have hprod_id (s' s : Fin (k * d) → Bool) :
      (∏ u : Fin M, ⟪ψ (padAuxZeros d k s' u),
        Matrix.toEuclideanCLM (𝕜 := ℂ)
          (pauliMatrix fun j => P (encBlockEmb r M c hc u j))
          (ψ (padAuxZeros d k s u))⟫_ℂ) =
      if s' = s then 1 else 0 := by
    have hstep (u : Fin M) :
        ⟪ψ (padAuxZeros d k s' u),
          Matrix.toEuclideanCLM (𝕜 := ℂ)
            (pauliMatrix fun j => P (encBlockEmb r M c hc u j))
            (ψ (padAuxZeros d k s u))⟫_ℂ =
        if padAuxZeros d k s' u = padAuxZeros d k s u then 1 else 0 := by
      rw [hB u, pauliMatrix_identity]
      simpa using hinner_id (padAuxZeros d k s' u) (padAuxZeros d k s u)
    simp_rw [hstep]
    by_cases hss : s' = s
    · subst hss; simp
    · rw [ite_eq_right hss]
      have hne : padAuxZeros d k s' ≠ padAuxZeros d k s :=
        fun h => hss (padAuxZeros_injective d k h)
      obtain ⟨u, hu⟩ := Function.ne_iff.mp hne
      exact Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)
  have hswap_out :
      (∑ s' : Fin (k * d) → Bool, ∑ s : Fin (k * d) → Bool,
        pauliMatrix P_A (sampleColSum rows m d k s') (sampleColSum rows m d k s) *
        ∏ u : Fin M, ⟪ψ (padAuxZeros d k s' u),
          Matrix.toEuclideanCLM (𝕜 := ℂ)
            (pauliMatrix fun j => P (encBlockEmb r M c hc u j))
            (ψ (padAuxZeros d k s u))⟫_ℂ) =
      ∑ s : Fin (k * d) → Bool,
        pauliMatrix P_A (sampleColSum rows m d k s) (sampleColSum rows m d k s) := by
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_eq_single s']
    · rw [hprod_id s' s', ite_eq_left rfl, mul_one]
    · intro s _ hs; rw [hprod_id s' s, ite_eq_right (Ne.symm hs), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hswap_out]
  -- Compare with `pauliExpect P_A (columnSampleCircuit rows m d k).preparedState`.
  rw [StatePrepCircuit.pauliExpect_preparedState_eq_inner (columnSampleCircuit rows m d k) P_A,
    columnSampleCircuit_pureVec_eq hd hmN, EuclideanSpace.inner_eq_star_dotProduct]
  change _ = (Matrix.mulVec (pauliMatrix (StatePrepCircuit.extendPauliIdentity P_A M))
      (∑ s : Fin (k * d) → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d) •
        ket ((splitRegisterEquiv r M).symm (sampleColSum rows m d k s, padAuxZeros d k s))).ofLp) ⬝ᵥ
    star (∑ s : Fin (k * d) → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d) •
      ket ((splitRegisterEquiv r M).symm (sampleColSum rows m d k s, padAuxZeros d k s))).ofLp
  have hamp_mul :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d) * star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d)) =
        (((2 ^ (k * d) : ℕ) : ℝ)⁻¹ : ℂ) := by
    have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
        (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [star_pow, ← mul_pow, h1, ← Complex.ofReal_pow, inv_pow]
    norm_cast
  have hmat_ext (s' s : Fin (k * d) → Bool) :
      pauliMatrix (StatePrepCircuit.extendPauliIdentity P_A M)
        ((splitRegisterEquiv r M).symm (sampleColSum rows m d k s', padAuxZeros d k s'))
        ((splitRegisterEquiv r M).symm (sampleColSum rows m d k s, padAuxZeros d k s)) =
      if s' = s then pauliMatrix P_A (sampleColSum rows m d k s) (sampleColSum rows m d k s)
      else 0 := by
    rw [pauliMatrix_apply, pauliMatrix_apply, ← Fintype.prod_equiv finSumFinEquiv _ _ fun _ => rfl,
      Fintype.prod_sum_type]
    have hL : (∏ i : Fin r,
        singlePauliMatrix (StatePrepCircuit.extendPauliIdentity P_A M (finSumFinEquiv (Sum.inl i)))
          ((splitRegisterEquiv r M).symm (sampleColSum rows m d k s', padAuxZeros d k s')
            (finSumFinEquiv (Sum.inl i)))
          ((splitRegisterEquiv r M).symm (sampleColSum rows m d k s, padAuxZeros d k s)
            (finSumFinEquiv (Sum.inl i)))) =
        ∏ i : Fin r, singlePauliMatrix (P_A i) (sampleColSum rows m d k s' i)
          (sampleColSum rows m d k s i) :=
      Finset.prod_congr rfl fun i _ => by
        simp [StatePrepCircuit.extendPauliIdentity_apply, finSumFinEquiv_apply_left, i.isLt]
    have hR : (∏ j : Fin M,
        singlePauliMatrix (StatePrepCircuit.extendPauliIdentity P_A M (finSumFinEquiv (Sum.inr j)))
          ((splitRegisterEquiv r M).symm (sampleColSum rows m d k s', padAuxZeros d k s')
            (finSumFinEquiv (Sum.inr j)))
          ((splitRegisterEquiv r M).symm (sampleColSum rows m d k s, padAuxZeros d k s)
            (finSumFinEquiv (Sum.inr j)))) =
        if s' = s then 1 else 0 := by
      have hterm (j : Fin M) :
          singlePauliMatrix
            (StatePrepCircuit.extendPauliIdentity P_A M (finSumFinEquiv (Sum.inr j)))
            ((splitRegisterEquiv r M).symm (sampleColSum rows m d k s', padAuxZeros d k s')
              (finSumFinEquiv (Sum.inr j)))
            ((splitRegisterEquiv r M).symm (sampleColSum rows m d k s, padAuxZeros d k s)
              (finSumFinEquiv (Sum.inr j))) =
          if padAuxZeros d k s' j = padAuxZeros d k s j then 1 else 0 := by
        have hge : ¬(r + j.val < r) := by omega
        simp [StatePrepCircuit.extendPauliIdentity_apply, finSumFinEquiv_apply_right, hge,
          Matrix.one_apply]
      simp_rw [hterm]
      by_cases hss : s' = s
      · subst hss; simp
      · rw [ite_eq_right hss]
        obtain ⟨j, hj⟩ := Function.ne_iff.mp
          (fun h => hss (padAuxZeros_injective d k h))
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
    rw [hL, hR]
    split_ifs with hss
    · subst hss; rw [mul_one]
    · rw [mul_zero]
  conv_rhs =>
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, dotProduct, Matrix.mulVec, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_sum, star_mul', Finset.mul_sum,
      Finset.sum_mul, ket_apply]
  let G (x y : Fin (r + M) → Bool) (s' s : Fin (k * d) → Bool) : ℂ :=
    pauliMatrix (StatePrepCircuit.extendPauliIdentity P_A M) x y *
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d) *
        if y = (splitRegisterEquiv r M).symm
          (sampleColSum rows m d k s, padAuxZeros d k s) then 1 else 0) *
      (star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (k * d)) *
        star (if x = (splitRegisterEquiv r M).symm
          (sampleColSum rows m d k s', padAuxZeros d k s') then (1 : ℂ) else 0))
  have hswapG :
      (∑ x : Fin (r + M) → Bool, ∑ s' : Fin (k * d) → Bool,
        ∑ y : Fin (r + M) → Bool, ∑ s : Fin (k * d) → Bool, G x y s' s) =
      ∑ s' : Fin (k * d) → Bool, ∑ s : Fin (k * d) → Bool,
        ∑ x : Fin (r + M) → Bool, ∑ y : Fin (r + M) → Bool, G x y s' s := by
    let e : ((Fin (r + M) → Bool) × (Fin (k * d) → Bool)) ×
        ((Fin (r + M) → Bool) × (Fin (k * d) → Bool)) ≃
      ((Fin (k * d) → Bool) × (Fin (k * d) → Bool)) ×
        ((Fin (r + M) → Bool) × (Fin (r + M) → Bool)) :=
      { toFun := fun ((x, s'), (y, s)) => ((s', s), (x, y))
        invFun := fun ((s', s), (x, y)) => ((x, s'), (y, s))
        left_inv := fun ((_, _), (_, _)) => rfl
        right_inv := fun ((_, _), (_, _)) => rfl }
    simpa only [Fintype.sum_prod_type] using Fintype.sum_equiv e
      (fun a => G a.1.1 a.2.1 a.1.2 a.2.2)
      (fun b => G b.2.1 b.2.2 b.1.1 b.1.2)
      (fun ((_, _), (_, _)) => rfl)
  change _ = ∑ x, ∑ s', ∑ y, ∑ s, G x y s' s
  rw [hswapG, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ => ?_
  have hx (s : Fin (k * d) → Bool) :
      (∑ x : Fin (r + M) → Bool, ∑ y : Fin (r + M) → Bool, G x y s' s) =
      if s' = s then
        (((2 ^ (k * d) : ℕ) : ℝ)⁻¹ : ℂ) *
          pauliMatrix P_A (sampleColSum rows m d k s) (sampleColSum rows m d k s)
      else 0 := by
    rw [Finset.sum_eq_single
      ((splitRegisterEquiv r M).symm (sampleColSum rows m d k s', padAuxZeros d k s'))]
    · rw [Finset.sum_eq_single
        ((splitRegisterEquiv r M).symm (sampleColSum rows m d k s, padAuxZeros d k s))]
      · dsimp only [G]
        rw [ite_eq_left rfl, ite_eq_left rfl, star_one, mul_one, mul_one, hmat_ext s' s]
        split_ifs with hss
        · linear_combination
            pauliMatrix P_A (sampleColSum rows m d k s) (sampleColSum rows m d k s) * hamp_mul
        · simp
      · intro y _ hy; simp [G, hy]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [G, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hx, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Every matrix entry of `pauliMatrix P` has norm at most `1`. -/
private theorem norm_pauliMatrix_entry_le_one {n : ℕ} (P : PauliString n) (a' a : Fin n → Bool) :
    ‖pauliMatrix P a' a‖ ≤ 1 := by
  rw [pauliMatrix_apply, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  cases P i <;> cases a' i <;> cases a i <;>
    simp [singlePauliMatrix_I, singlePauliMatrix_X, singlePauliMatrix_Y, singlePauliMatrix_Z,
      pauliX_apply, pauliY_apply, pauliZ_apply]

/-- If `P` acts nontrivially on at least one encoded auxiliary block, then its expectation on
`pureSampleCircuit` has magnitude at most `2 * η` (`main.tex:770-817`). -/
private theorem pureSampleCircuit_pauliExpect_nontrivial {flatGs : List GateCode}
    {rows : List (List Bool)} {m d k c : ℕ} {η : ℝ} (hd : 0 < d) (hmN : m ≤ 2 ^ d) (hc : 1 ≤ c)
    (hflat : ∀ g ∈ flatGs, g.WellFormed c)
    (hη_pos : 0 ≤ η) (h2η_le : 2 * η ≤ 1)
    (hη_bound : ∀ (x y : Bool) (Q : PauliString c), Q ≠ pauliIdentity c →
      ‖⟪Circuit.run (Circuit.ofCodes c flatGs) (flatInput c x),
          Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix Q)
            (Circuit.run (Circuit.ofCodes c flatGs) (flatInput c y))⟫_ℂ‖ ≤ η)
    (P : PauliString (rows.length + (k * d + d) * c))
    (hB : ∃ u₀ : Fin (k * d + d),
      (fun j : Fin c => P (encBlockEmb rows.length (k * d + d) c hc u₀ j)) ≠ pauliIdentity c) :
    ‖pauliExpect P (pureSampleCircuit flatGs rows m d k c).preparedState‖ ≤ 2 * η := by
  let r := rows.length
  let M := k * d + d
  let P_A : PauliString r := fun i => P ⟨i.val, by omega⟩
  let P_blk (u : Fin M) : PauliString c := fun j => P (encBlockEmb r M c hc u j)
  let ψ (b : Bool) : Qubits c := Circuit.run (Circuit.ofCodes c flatGs) (flatInput c b)
  rw [pureSampleCircuit_pauliExpect_eq hd hmN hc hflat P, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsum_le :
      ‖∑ s' : Fin (k * d) → Bool, ∑ s : Fin (k * d) → Bool,
        pauliMatrix P_A (sampleColSum rows m d k s') (sampleColSum rows m d k s) *
        ∏ u : Fin M, ⟪ψ (padAuxZeros d k s' u),
          Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (P_blk u))
            (ψ (padAuxZeros d k s u))⟫_ℂ‖ ≤
      ∑ s' : Fin (k * d) → Bool, ∑ s : Fin (k * d) → Bool,
        ∏ u : Fin M, ‖⟪ψ (padAuxZeros d k s' u),
          Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (P_blk u))
            (ψ (padAuxZeros d k s u))⟫_ℂ‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s' _ => (norm_sum_le _ _).trans ?_)
    refine Finset.sum_le_sum fun s _ => ?_
    rw [norm_mul, norm_prod]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (norm_pauliMatrix_entry_le_one P_A _ _)
  refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
  -- Split `∏ u : Fin (k * d + d)` into `Fin (k * d)` (sample bits) and `Fin d` (scratch `false`).
  have hsplit_prod (s' s : Fin (k * d) → Bool) :
      (∏ u : Fin M, ‖⟪ψ (padAuxZeros d k s' u),
        Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (P_blk u))
          (ψ (padAuxZeros d k s u))⟫_ℂ‖) =
      (∏ i : Fin (k * d), ‖⟪ψ (s' i),
        Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (P_blk (Fin.castAdd d i)))
          (ψ (s i))⟫_ℂ‖) *
      (∏ j : Fin d, ‖⟪ψ false,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (P_blk (Fin.natAdd (k * d) j)))
          (ψ false)⟫_ℂ‖) := by
    rw [← Fintype.prod_equiv finSumFinEquiv _ _ fun _ => rfl, Fintype.prod_sum_type]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
      (Finset.prod_congr rfl fun j _ => ?_)
    · rw [finSumFinEquiv_apply_left, padAuxZeros_castAdd, padAuxZeros_castAdd]
    · rw [finSumFinEquiv_apply_right, padAuxZeros_natAdd, padAuxZeros_natAdd]
  simp_rw [hsplit_prod, ← Finset.sum_mul, ← mul_assoc]
  -- Factor `2^{-(k*d)} * ∑ s', ∑ s, ∏ i, f i (s' i) (s i) = ∏ i, ((1/2) * ∑ b', ∑ b, f i b' b)`.
  let fSamp (i : Fin (k * d)) : ℝ :=
    (1 / 2 : ℝ) * ∑ b' : Bool, ∑ b : Bool,
      ‖⟪ψ b', Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (P_blk (Fin.castAdd d i))) (ψ b)⟫_ℂ‖
  let fScr (j : Fin d) : ℝ :=
    ‖⟪ψ false,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (P_blk (Fin.natAdd (k * d) j))) (ψ false)⟫_ℂ‖
  have hfactor_samp :
      ((2 ^ (k * d) : ℕ) : ℝ)⁻¹ *
        (∑ s' : Fin (k * d) → Bool, ∑ s : Fin (k * d) → Bool,
          ∏ i : Fin (k * d), ‖⟪ψ (s' i),
            Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (P_blk (Fin.castAdd d i)))
              (ψ (s i))⟫_ℂ‖) =
      ∏ i : Fin (k * d), fSamp i := by
    have hps :
        (∑ s' : Fin (k * d) → Bool, ∑ s : Fin (k * d) → Bool,
          ∏ i : Fin (k * d), ‖⟪ψ (s' i),
            Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (P_blk (Fin.castAdd d i)))
              (ψ (s i))⟫_ℂ‖) =
        ∏ i : Fin (k * d), ∑ b' : Bool, ∑ b : Bool,
          ‖⟪ψ b', Matrix.toEuclideanCLM (𝕜 := ℂ)
            (pauliMatrix (P_blk (Fin.castAdd d i))) (ψ b)⟫_ℂ‖ := by
      have h1 (s' : Fin (k * d) → Bool) :
          (∑ s : Fin (k * d) → Bool,
            ∏ i : Fin (k * d), ‖⟪ψ (s' i),
              Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (P_blk (Fin.castAdd d i)))
                (ψ (s i))⟫_ℂ‖) =
          ∏ i : Fin (k * d), ∑ b : Bool,
            ‖⟪ψ (s' i), Matrix.toEuclideanCLM (𝕜 := ℂ)
              (pauliMatrix (P_blk (Fin.castAdd d i))) (ψ b)⟫_ℂ‖ :=
        (Fintype.prod_sum fun i b =>
          ‖⟪ψ (s' i), Matrix.toEuclideanCLM (𝕜 := ℂ)
            (pauliMatrix (P_blk (Fin.castAdd d i))) (ψ b)⟫_ℂ‖).symm
      simp_rw [h1]
      exact (Fintype.prod_sum fun i b' => ∑ b : Bool,
        ‖⟪ψ b', Matrix.toEuclideanCLM (𝕜 := ℂ)
          (pauliMatrix (P_blk (Fin.castAdd d i))) (ψ b)⟫_ℂ‖).symm
    rw [hps]
    simp only [fSamp, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    rw [one_div, inv_pow]; push_cast; rfl
  rw [hfactor_samp]
  have hinner_id (b' b : Bool) : ‖⟪ψ b', ψ b⟫_ℂ‖ = if b' = b then 1 else 0 := by
    dsimp only [ψ, Circuit.run]
    rw [LinearIsometryEquiv.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    have hket : (ket (flatInput c b)).ofLp ⬝ᵥ star (ket (flatInput c b')).ofLp =
        if flatInput c b' = flatInput c b then 1 else 0 := by
      simp only [dotProduct, ket_apply, Pi.star_apply, apply_ite star, star_one, star_zero,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hket]
    have hiff : flatInput c b' = flatInput c b ↔ b' = b := by
      constructor
      · intro h; simpa [flatInput_apply] using congrFun h ⟨0, by omega⟩
      · rintro rfl; rfl
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp
  have hfSamp_nn (i : Fin (k * d)) : 0 ≤ fSamp i := by
    dsimp only [fSamp]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      norm_nonneg _)
  have hfScr_nn (j : Fin d) : 0 ≤ fScr j := norm_nonneg _
  have hfSamp_le_one (i : Fin (k * d)) : fSamp i ≤ 1 := by
    dsimp only [fSamp]
    by_cases hP : P_blk (Fin.castAdd d i) = pauliIdentity c
    · rw [hP, pauliMatrix_identity]
      simp [hinner_id]
    · have hsum : (∑ b' : Bool, ∑ b : Bool,
          ‖⟪ψ b', Matrix.toEuclideanCLM (𝕜 := ℂ)
            (pauliMatrix (P_blk (Fin.castAdd d i))) (ψ b)⟫_ℂ‖) ≤ 4 * η := by
        rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        linarith [hη_bound true true _ hP, hη_bound true false _ hP,
          hη_bound false true _ hP, hη_bound false false _ hP]
      linarith
  have hfScr_le_one (j : Fin d) : fScr j ≤ 1 := by
    dsimp only [fScr]
    by_cases hP : P_blk (Fin.natAdd (k * d) j) = pauliIdentity c
    · rw [hP, pauliMatrix_identity]
      simpa using (hinner_id false false).le
    · linarith [hη_bound false false _ hP]
  have hprod_samp_le : ∏ i : Fin (k * d), fSamp i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => hfSamp_nn i) (fun i _ => hfSamp_le_one i)
  have hprod_scr_le : ∏ j : Fin d, fScr j ≤ 1 :=
    Finset.prod_le_one₀ (fun j _ => hfScr_nn j) (fun j _ => hfScr_le_one j)
  obtain ⟨u₀, hu₀⟩ := hB
  by_cases hu : u₀.val < k * d
  · let i₀ : Fin (k * d) := ⟨u₀.val, hu⟩
    have hi₀_eq : Fin.castAdd d i₀ = u₀ := Fin.ext rfl
    have hf_i0 : fSamp i₀ ≤ 2 * η := by
      dsimp only [fSamp]
      rw [hi₀_eq]
      have hsum : (∑ b' : Bool, ∑ b : Bool,
          ‖⟪ψ b', Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliMatrix (P_blk u₀)) (ψ b)⟫_ℂ‖) ≤ 4 * η := by
        rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
        linarith [hη_bound true true _ hu₀, hη_bound true false _ hu₀,
          hη_bound false true _ hu₀, hη_bound false false _ hu₀]
      linarith
    have hprod_i0 : ∏ i : Fin (k * d), fSamp i ≤ 2 * η := by
      rw [← Finset.mul_prod_erase Finset.univ fSamp (Finset.mem_univ i₀)]
      exact mul_le_of_le_one_right (hfSamp_nn i₀)
        (Finset.prod_le_one₀ (fun i _ => hfSamp_nn i) (fun i _ => hfSamp_le_one i)) |>.trans hf_i0
    exact (mul_le_of_le_one_right (Finset.prod_nonneg fun i _ => hfSamp_nn i) hprod_scr_le).trans
      hprod_i0
  · let j₀ : Fin d := ⟨u₀.val - k * d, by omega⟩
    have hj₀_eq : Fin.natAdd (k * d) j₀ = u₀ := Fin.ext (by dsimp only [j₀, Fin.natAdd]; omega)
    have hf_j0 : fScr j₀ ≤ 2 * η := by
      dsimp only [fScr]
      rw [hj₀_eq]
      linarith [hη_bound false false _ hu₀]
    have hprod_j0 : ∏ j : Fin d, fScr j ≤ 2 * η := by
      rw [← Finset.mul_prod_erase Finset.univ fScr (Finset.mem_univ j₀)]
      exact (mul_le_of_le_one_right (hfScr_nn j₀)
        (Finset.prod_le_one₀ (fun j _ => hfScr_nn j) (fun j _ => hfScr_le_one j))).trans hf_j0
    exact (mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => hfScr_nn j) hprod_samp_le).trans
      hprod_j0

/-! ### Part 3: Polynomial-time reduction to `PureLPC` and Proposition 5.1 (`prop:pure-np-hard`) -/

/-- The deterministic polynomial-time reduction `pureLPCReduction` from `(p₁ / q₁)-GapMWC` to
`PureLPC` (`main.tex:708-829`), parameterized by a constant-size Pauli-flat encoding `(c, flatGs)`.
-/
def pureLPCReduction (p₁ q₁ c : ℕ) (flatGs : List GateCode) (I : GapMWCInstance) : LPCInstance :=
  let basis := gaussElimRows I.cols I.entries
  if basis.length = 0 ∨ I.threshold = 0 then trivialYesLPC
  else if I.cols ≤ I.threshold then trivialYesLPC
  else
    let d := pow2Log p₁ q₁ I.cols
    let N := 2 ^ d
    let k := chooseK p₁ q₁ N I.threshold
    { circuit := pureSampleCircuit flatGs basis I.cols d k c
      eps := redEps N I.threshold k }

section PurePolyTime

attribute [local irreducible] encUnary encNat encBits encBool encPair encList encRat

private theorem computableInPolyTime_encWire (c : ℕ) :
    ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => encWire q.1.1.1 q.1.1.2 c q.1.2 q.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encUnary) encUnary := by
  let encP := encPair (encPair encUnary encUnary) encUnary
  let encQ := encPair encP encUnary
  have hr : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1) encQ encUnary :=
    ((ComputableInPolyTime.fst encP encUnary).trans (ComputableInPolyTime.fst _ _)).trans
      (ComputableInPolyTime.fst _ _)
  have hM : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.2) encQ encUnary :=
    ((ComputableInPolyTime.fst encP encUnary).trans (ComputableInPolyTime.fst _ _)).trans
      (ComputableInPolyTime.snd _ _)
  have hu : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2) encQ encUnary :=
    (ComputableInPolyTime.fst encP encUnary).trans (ComputableInPolyTime.snd _ _)
  have hj : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd encP encUnary
  have hj0 := ComputableInPolyTime.unary_beq hj (ComputableInPolyTime.const 0)
  have htrue := ComputableInPolyTime.unary_add' hr hu
  have hfalse := ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hr hM)
      (ComputableInPolyTime.unary_mul' hu (ComputableInPolyTime.const (c - 1))))
    (ComputableInPolyTime.unary_sub' hj (ComputableInPolyTime.const 1))
  exact (ComputableInPolyTime.ite' hj0 htrue hfalse).of_enc_eq fun q =>
    congrArg encUnary (by unfold encWire; by_cases h : q.2 = 0 <;> simp [h])

private theorem computableInPolyTime_flatEncBlocks (c : ℕ) (flatGs : List GateCode) :
    ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (List.range p.2).flatMap fun u => flatGs.map (mapGateCodeWires (encWire p.1 p.2 c u)))
      (encPair encUnary encUnary) (encList encGateCode) := by
  let encIn := encPair encUnary encUnary
  let encU := encPair encIn encUnary
  have hgate : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ℕ) × GateCode => mapGateCodeWires (encWire q.1.1.1 q.1.1.2 c q.1.2) q.2)
      (encPair encU encGateCode) encGateCode := by
    let encG := encPair encU encGateCode
    have hp := ComputableInPolyTime.fst encU encGateCode
    have hg := ComputableInPolyTime.snd encU encGateCode
    have hflag : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × GateCode => q.2.1) encG encBool :=
      hg.trans (ComputableInPolyTime.fst encBool (encPair encUnary (encList encUnary)))
    have htgt : ComputableInPolyTime (fun q : ((ℕ × ℕ) × ℕ) × GateCode => q.2.2.1) encG encUnary :=
      hg.trans ((ComputableInPolyTime.snd _ _).trans (ComputableInPolyTime.fst _ _))
    have hctrls : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × GateCode => q.2.2.2) encG (encList encUnary) :=
      hg.trans ((ComputableInPolyTime.snd _ _).trans (ComputableInPolyTime.snd _ _))
    have htgt' := (hp.prod htgt).trans (computableInPolyTime_encWire c)
    have hctrls' : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ℕ) × GateCode =>
          q.2.2.2.map (encWire q.1.1.1 q.1.1.2 c q.1.2))
        encG (encList encUnary) :=
      ComputableInPolyTime.mapWithInput hctrls
        (((ComputableInPolyTime.fst encG encUnary).trans hp).prod
          (ComputableInPolyTime.snd encG encUnary) |>.trans (computableInPolyTime_encWire c))
    exact (hflag.prod (htgt'.prod hctrls')).of_enc_eq fun _ => rfl
  have hblock : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => flatGs.map (mapGateCodeWires (encWire q.1.1 q.1.2 c q.2)))
      encU (encList encGateCode) :=
    ComputableInPolyTime.mapWithInput (ComputableInPolyTime.const flatGs) hgate
  exact ComputableInPolyTime.flatMapWithInput
    ((ComputableInPolyTime.snd encUnary encUnary).trans ComputableInPolyTime.range) hblock

theorem computableInPolyTime_pureLPCReduction (p₁ q₁ c : ℕ) (flatGs : List GateCode) :
    ComputableInPolyTime (pureLPCReduction p₁ q₁ c flatGs) encGapMWCInstance encLPCInstance := by
  have hm := computableInPolyTime_GapMWCInstance_cols
  have hes := computableInPolyTime_GapMWCInstance_entries
  have ht := computableInPolyTime_GapMWCInstance_threshold
  have hbasis := (hm.prod hes).trans computableInPolyTime_gaussElimRows
  have hr := hbasis.trans (ComputableInPolyTime.length_list encBits)
  have hd := hm.trans (computableInPolyTime_pow2Log p₁ q₁)
  have hN := hm.trans (computableInPolyTime_twoPow_pow2Log p₁ q₁)
  have hk := (hN.prod ht).trans (computableInPolyTime_chooseK p₁ q₁)
  have hM := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hk hd) hd
  have hout := ComputableInPolyTime.unary_add' hr
    (ComputableInPolyTime.unary_mul' hM (ComputableInPolyTime.const c))
  have hhad := computableInPolyTime_hadamardCodes hr (ComputableInPolyTime.unary_mul' hk hd)
  have hcl := ((hbasis.prod hm).prod (hd.prod hk)).trans
    computableInPolyTime_columnSampleClassicalCodes
  have henc := (hr.prod hM).trans (computableInPolyTime_flatEncBlocks c flatGs)
  have hgates := ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hhad hcl) henc
  have hcirc := computableInPolyTime_StatePrepCircuit_mk hout (ComputableInPolyTime.const 0) hgates
  have heps := ((hN.prod ht).prod hk).trans computableInPolyTime_redEps
  have hmain := computableInPolyTime_LPCInstance_mk hcirc heps
  have hcond1 : ComputableInPolyTime
      (fun I : GapMWCInstance =>
        decide ((gaussElimRows I.cols I.entries).length = 0 ∨ I.threshold = 0))
      encGapMWCInstance encBool :=
    (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_beq hr (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.binary_le' ht (ComputableInPolyTime.const 0))).of_enc_eq fun I =>
      congrArg encBool (by
        by_cases h1 : (gaussElimRows I.cols I.entries).length = 0 <;>
          by_cases h2 : I.threshold = 0 <;> simp [h1, h2])
  have hcond2 : ComputableInPolyTime
      (fun I : GapMWCInstance => decide (I.cols ≤ I.threshold))
      encGapMWCInstance encBool :=
    ComputableInPolyTime.binary_le' (hm.trans ComputableInPolyTime.unary_to_binary) ht
  exact (ComputableInPolyTime.ite' hcond1 (ComputableInPolyTime.const trivialYesLPC)
    (ComputableInPolyTime.ite' hcond2 (ComputableInPolyTime.const trivialYesLPC) hmain)).of_enc_eq
    fun I => congrArg encLPCInstance (by
      dsimp only [pureLPCReduction, pureSampleGates]
      by_cases h1 : (gaussElimRows I.cols I.entries).length = 0 ∨ I.threshold = 0
      · rw [ite_eq_left h1, ite_eq_left (decide_eq_true h1)]
      · by_cases h2 : I.cols ≤ I.threshold
        · rw [ite_eq_right h1, ite_eq_right (mt of_decide_eq_true h1),
            ite_eq_left h2, ite_eq_left (decide_eq_true h2)]
        · rw [ite_eq_right h1, ite_eq_right (mt of_decide_eq_true h1),
            ite_eq_right h2, ite_eq_right (mt of_decide_eq_true h2)]
          rfl)

end PurePolyTime

/-- Pure-state polynomial-time reduction from `λ-GapMWC` to `PureLPC` for every real `λ > 1`
(`main.tex:708-829`). -/
theorem gapMWC_polyTimeReducible_PureLPC {lam : ℝ} (hlam : 1 < lam) :
    PromiseProblem.PolyTimeReducible encGapMWCInstance encLPCInstance (GapMWC lam) PureLPC := by
  -- Pick a rational `r = p₁ / q₁ ∈ (1, lam)`.
  obtain ⟨r, hr1, hrlam⟩ := exists_rat_btwn hlam
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < (r : ℝ) := by linarith
    exact_mod_cast this
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hden_pos : 0 < r.den := r.pos
  have hnum_cast : ((r.num.natAbs : ℕ) : ℝ) = (r.num : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
  have hgt : r.den < r.num.natAbs := by
    have h1 : (r.den : ℝ) < (r.num : ℝ) := by
      have hr' : (1 : ℝ) < (r.num : ℝ) / (r.den : ℝ) := by rwa [← Rat.cast_def]
      rwa [one_lt_div (by exact_mod_cast hden_pos : (0 : ℝ) < r.den)] at hr'
    have h3 : (r.den : ℝ) < ((r.num.natAbs : ℕ) : ℝ) := by linarith
    exact_mod_cast h3
  let p₁ : ℕ := r.num.natAbs
  let q₁ : ℕ := r.den
  have hr_eq : ((p₁ : ℝ) / (q₁ : ℝ)) = (r : ℝ) := by rw [Rat.cast_def, hnum_cast]
  -- Choose `η = ε₀ / 4 > 0` where `ε₀` is the constant threshold lower bound from Theorem 4.4.
  let ε₀ : ℝ :=
    min (1 / 2) (Real.exp (-((r : ℝ) * Real.log 2 / ((r : ℝ) - 1) ^ 2) - 1 / ((r : ℝ) - 1)))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (Real.exp_pos _)
  have hε₀_le : ε₀ ≤ 1 / 2 := min_le_left _ _
  let η : ℝ := ε₀ / 4
  have hη_pos : 0 < η := by positivity
  obtain ⟨c, flatGs, hc3, hflat_wf, hflat_bound⟩ := exists_gateCode_pauli_flat_encoding hη_pos
  have hc1 : 1 ≤ c := by omega
  obtain ⟨_, hmix_yes, hmix_no, hmix_extra⟩ :=
    lpcReduction_polyTimeReducible (p₁ := p₁) (q₁ := q₁) hden_pos hgt
  have hbasis_pos : ∀ I : GapMWCInstance, I.WellFormed → I.code ≠ ⊥ →
      0 < (gaussElimRows I.cols I.entries).length := by
    intro I hwf hne
    by_contra h0
    have hlen : (gaussElimRows I.cols I.entries).length = 0 := by omega
    apply hne
    rw [← gaussElimRows_code_eq I (I.wellFormed_iff.mp hwf).1]
    ext v
    simp only [Matrix.generatedBy_def, LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨x, rfl⟩
      have hx0 : x = 0 := funext fun i => absurd i.isLt (by omega)
      simp [hx0]
    · rintro rfl; exact ⟨0, by simp⟩
  have htrivial_yes : trivialYesLPC ∈ PureLPC.yes := by
    rw [mem_yes_PureLPC]
    refine ⟨?_, (StatePrepCircuit.isPure_iff _).mpr rfl⟩
    rw [mem_yes_LPC]
    refine ⟨(LPCInstance.wellFormed_iff _).mpr
        ⟨by rw [StatePrepCircuit.wellFormed_iff]; simp, by norm_num, by norm_num⟩,
      pauliZString (fun _ : Fin 1 => (1 : ZMod 2)), ?_, ?_⟩
    · intro h; exact one_ne_zero (congrFun ((pauliZString_eq_identity_iff _).mp h) 0)
    · rw [StatePrepCircuit.pauliExpect_preparedState_eq_inner trivialYesLPC.circuit]
      have hpure : trivialYesLPC.circuit.pureVec = ket (fun _ : Fin (1 + 0) => false) := by
        rw [StatePrepCircuit.pureVec_eq]; simp [Circuit.run]; rfl
      rw [hpure]
      have hext : StatePrepCircuit.extendPauliIdentity
            (pauliZString fun _ : Fin 1 => (1 : ZMod 2)) 0 =
          pauliZString fun _ : Fin (1 + 0) => (1 : ZMod 2) := by
        funext i; simp [StatePrepCircuit.extendPauliIdentity_apply, pauliZString_apply]
      rw [hext, EuclideanSpace.inner_eq_star_dotProduct]
      change ((1 / 2 : ℚ) : ℝ) ≤
        ‖(Matrix.mulVec (pauliMatrix (pauliZString fun _ : Fin 1 => (1 : ZMod 2)))
          (ket (fun _ : Fin 1 => false)).ofLp) ⬝ᵥ star (ket (fun _ : Fin 1 => false)).ofLp‖
      simp only [dotProduct, Matrix.mulVec, ket_apply, Pi.star_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, apply_ite star, star_one, star_zero]
      rw [pauliMatrix_apply]
      simp [pauliZString_apply, singlePauliMatrix_Z, pauliZ_apply]
      norm_num
  refine ⟨pureLPCReduction p₁ q₁ c flatGs,
    computableInPolyTime_pureLPCReduction p₁ q₁ c flatGs, ?_, ?_⟩
  · -- Completeness (`I ∈ (GapMWC lam).yes → pureLPCReduction ... I ∈ PureLPC.yes`).
    intro I hI
    have hI_r : I ∈ (GapMWC ((p₁ : ℝ) / (q₁ : ℝ))).yes := by
      rw [mem_yes_GapMWC] at hI ⊢; exact hI
    rw [mem_yes_GapMWC] at hI
    obtain ⟨hwf, hne, _⟩ := hI
    have hwf' := I.wellFormed_iff.mp hwf
    have hpos_r := hbasis_pos I hwf hne
    have ht1 : 1 ≤ I.threshold := hwf'.2.2
    have hnot1 : ¬((gaussElimRows I.cols I.entries).length = 0 ∨ I.threshold = 0) := by omega
    unfold pureLPCReduction
    rw [ite_eq_right hnot1]
    by_cases htm : I.cols ≤ I.threshold
    · rw [ite_eq_left htm]; exact htrivial_yes
    · rw [ite_eq_right htm]
      let basis := gaussElimRows I.cols I.entries
      let d := pow2Log p₁ q₁ I.cols
      let N := 2 ^ d
      let k := chooseK p₁ q₁ N I.threshold
      have htm' : I.threshold < I.cols := by omega
      have hN_gt : 2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (I.cols : ℝ) < (N : ℝ) :=
        two_pow_pow2Log_gt hden_pos
      have hmN : I.cols ≤ N := by
        have h1 : (1 : ℝ) < (p₁ : ℝ) / (q₁ : ℝ) := by rw [hr_eq]; exact hr1
        have : (I.cols : ℝ) < (N : ℝ) := by
          have : (0 : ℝ) < (I.cols : ℝ) := by exact_mod_cast (show 0 < I.cols by omega)
          nlinarith
        exact_mod_cast this.le
      have hmix_I := hmix_yes I hI_r
      rw [lpcReduction_eq_columnSample hnot1 htm, mem_yes_LPC] at hmix_I
      obtain ⟨hmix_wf, P_A, hPA_ne, hPA_ge⟩ := hmix_I
      have hmix_wf' := (LPCInstance.wellFormed_iff _).mp hmix_wf
      let P_full : PauliString (basis.length + (k * d + d) * c) :=
        StatePrepCircuit.extendPauliIdentity P_A ((k * d + d) * c)
      rw [mem_yes_PureLPC, mem_yes_LPC]
      refine ⟨⟨(LPCInstance.wellFormed_iff _).mpr
          ⟨wellFormed_pureSampleCircuit (pow2Log_pos p₁ q₁ I.cols) hc1 hflat_wf,
            hmix_wf'.2.1, hmix_wf'.2.2⟩,
        P_full, ?_, ?_⟩, (StatePrepCircuit.isPure_iff _).mpr rfl⟩
      · intro hId
        apply hPA_ne
        funext i
        have hi := congrFun hId ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
        simpa [P_full, StatePrepCircuit.extendPauliIdentity_apply, i.isLt,
          pauliIdentity_apply] using hi
      · have hB_triv : ∀ u : Fin (k * d + d),
            (fun j : Fin c => P_full (encBlockEmb basis.length (k * d + d) c hc1 u j)) =
              pauliIdentity c := fun u => funext fun j => by
          have hge : ¬((encBlockEmb basis.length (k * d + d) c hc1 u j).val < basis.length) := by
            rw [encBlockEmb_apply_val]; unfold encWire; split_ifs <;> omega
          dsimp only [P_full]
          rw [StatePrepCircuit.extendPauliIdentity_apply, dite_eq_right hge, pauliIdentity_apply]
        rw [pureSampleCircuit_pauliExpect_trivial (pow2Log_pos p₁ q₁ I.cols) hmN hc1 hflat_wf
          P_full hB_triv]
        have hPA_eq : (fun i : Fin basis.length => P_full ⟨i.val, by omega⟩) = P_A :=
          funext fun i => by
            dsimp only [P_full]
            rw [StatePrepCircuit.extendPauliIdentity_apply, dite_eq_left i.isLt]
        rw [hPA_eq]
        exact hPA_ge
  · -- Soundness (`I ∈ (GapMWC lam).no → pureLPCReduction ... I ∈ PureLPC.no`).
    intro I hI
    rw [mem_no_GapMWC] at hI
    obtain ⟨hwf, hne, _, hgt_min⟩ := hI
    have hwf' := I.wellFormed_iff.mp hwf
    have hpos_r := hbasis_pos I hwf hne
    have ht1 : 1 ≤ I.threshold := hwf'.2.2
    have hI_r : I ∈ (GapMWC ((p₁ : ℝ) / (q₁ : ℝ))).no := by
      rw [mem_no_GapMWC, hr_eq]
      have ht_pos : (0 : ℝ) < (I.threshold : ℝ) := by exact_mod_cast ht1
      exact ⟨hwf, hne, hr1, by nlinarith⟩
    have hmin_le : I.minDist ≤ I.cols := I.minDist_le_cols hne
    have htm' : I.threshold < I.cols := by
      have h1 : (I.threshold : ℝ) < (I.minDist : ℝ) := by
        have ht_pos : (0 : ℝ) < (I.threshold : ℝ) := by exact_mod_cast ht1
        nlinarith
      have h2 : (I.minDist : ℝ) ≤ (I.cols : ℝ) := by exact_mod_cast hmin_le
      exact_mod_cast lt_of_lt_of_le h1 h2
    have hnot1 : ¬((gaussElimRows I.cols I.entries).length = 0 ∨ I.threshold = 0) := by omega
    have hnot2 : ¬(I.cols ≤ I.threshold) := by omega
    unfold pureLPCReduction
    rw [ite_eq_right hnot1, ite_eq_right hnot2]
    let basis := gaussElimRows I.cols I.entries
    let d := pow2Log p₁ q₁ I.cols
    let N := 2 ^ d
    let k := chooseK p₁ q₁ N I.threshold
    have hN_gt : 2 * ((p₁ : ℝ) / (q₁ : ℝ)) * (I.cols : ℝ) < (N : ℝ) :=
      two_pow_pow2Log_gt hden_pos
    have hmN : I.cols ≤ N := by
      have h1 : (1 : ℝ) < (p₁ : ℝ) / (q₁ : ℝ) := by rw [hr_eq]; exact hr1
      have : (I.cols : ℝ) < (N : ℝ) := by
        have : (0 : ℝ) < (I.cols : ℝ) := by exact_mod_cast (show 0 < I.cols by omega)
        nlinarith
      exact_mod_cast this.le
    have hmix_I := hmix_no I hI_r
    rw [lpcReduction_eq_columnSample hnot1 hnot2, mem_no_LPC] at hmix_I
    obtain ⟨hmix_wf, hmix_bound⟩ := hmix_I
    have hmix_wf' := (LPCInstance.wellFormed_iff _).mp hmix_wf
    have hε₀_le_eps : ε₀ ≤ ((redEps N I.threshold k : ℚ) : ℝ) := by
      have h := (hmix_extra I (Or.inr hI_r)).1
      rw [lpcReduction_eq_columnSample hnot1 hnot2] at h
      simpa only [ε₀, hr_eq] using h
    rw [mem_no_PureLPC, mem_no_LPC]
    refine ⟨⟨(LPCInstance.wellFormed_iff _).mpr
        ⟨wellFormed_pureSampleCircuit (pow2Log_pos p₁ q₁ I.cols) hc1 hflat_wf,
          hmix_wf'.2.1, hmix_wf'.2.2⟩,
      fun P hP => ?_⟩, (StatePrepCircuit.isPure_iff _).mpr rfl⟩
    by_cases hB : ∃ u₀ : Fin (k * d + d),
        (fun j : Fin c => P (encBlockEmb basis.length (k * d + d) c hc1 u₀ j)) ≠ pauliIdentity c
    · have hle := pureSampleCircuit_pauliExpect_nontrivial (pow2Log_pos p₁ q₁ I.cols) hmN hc1
        hflat_wf hη_pos.le (by dsimp only [η]; linarith) hflat_bound P hB
      have h2η : 2 * η ≤ ((redEps N I.threshold k : ℚ) : ℝ) / 2 := by
        dsimp only [η]; linarith
      exact hle.trans h2η
    · push Not at hB
      rw [pureSampleCircuit_pauliExpect_trivial (pow2Log_pos p₁ q₁ I.cols) hmN hc1 hflat_wf P hB]
      let P_A : PauliString basis.length :=
        fun i => P ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩
      have hPA_ne : P_A ≠ pauliIdentity basis.length := by
        intro hId
        apply hP
        funext q
        have hpre := (pureRegisterEquiv basis.length (k * d + d) c hc1).apply_symm_apply q
        cases hinv : (pureRegisterEquiv basis.length (k * d + d) c hc1).symm q with
        | inl i =>
          rw [hinv] at hpre; rw [← hpre]
          simpa [P_A, pureRegisterEquiv, pauliIdentity_apply] using congrFun hId i
        | inr p =>
          rw [hinv] at hpre; rw [← hpre]
          simpa [pureRegisterEquiv, pauliIdentity_apply] using congrFun (hB p.1) p.2
      exact hmix_bound P_A hPA_ne

/-- **Proposition 5.1 (`prop:pure-np-hard`, `main.tex:708-829`)**: If `LPC` restricted to pure
states (`PureLPC`) is in `PromiseBQP`, then `NP ⊆ BQP`. -/
theorem pure_lpc_in_BQP_implies_NP_subset_BQP
    (hBQP : PureLPC ∈ PromiseBQP encLPCInstance)
    {α : Type} (enc : α ↪ List Bool) :
    NP enc ⊆ BQP enc :=
  coro_hardness_of_code
    (promise_polyTimeReducible_mem_PromiseBQP
      (gapMWC_polyTimeReducible_PureLPC (by norm_num : (1 : ℝ) < 9 / 8)) hBQP) enc

end Papers.arxiv_2606_19545
