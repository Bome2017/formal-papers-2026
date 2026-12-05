module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xabier Gutiérrez, Lorenzo Laneve, Mikel
   Sanz, "Quantum Eigenvalue Transformations for Arbitrary Matrices", arXiv:2604.19688,
   https://arxiv.org/abs/2604.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19688.Regularization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Elementary Reversible Quantum Circuits and Controlled Incrementer

This module builds explicit elementary `{NOT, CNOT, Toffoli}` quantum circuits in
`Cslib.Quantum.Circuit` (`CslibFrontier.Computability.Circuit.Quantum.Basic`) implementing the
controlled `b`-bit quantum incrementer `C(Q_{2^b})` and its inverse `C(Q_{2^b}†)` in `3b`
elementary gates with `b` clean ancillas (`main.tex:440`).

## Main definitions

* `IsElementaryGate`: predicate characterizing elementary `{NOT, CNOT, Toffoli}` placed gates.
* `mkNot`, `mkCnot`, `mkToffoli`: elementary gate constructors.
* `liftCircuit`: embeds a circuit along a wire injection `Fin m ↪ Fin n`.
* `ctrlIncCircuit`, `ctrlDecCircuit`: `3b`-gate circuits for `C(Q_{2^b})` and `C(Q_{2^b}†)`.

## Main results

* `circuit_eval_reverse_eval`: reversing an elementary circuit computes its exact inverse.
* `liftCircuit_eval_ket`: basis-state semantics of wire-lifted elementary circuits.
* `ctrlIncCircuit_length`, `ctrlIncCircuit_elementary`, `ctrlIncCircuit_eval_ket`: `3b`-gate
  elementary implementation of `C(Q_{2^b})` with clean ancilla restoration.
* `ctrlDecCircuit_length`, `ctrlDecCircuit_elementary`, `ctrlDecCircuit_eval_ket`: `3b`-gate
  elementary implementation of `C(Q_{2^b}†)` with clean ancilla restoration.
-/

namespace Papers.arxiv_2604_19688

public section

/-! ### Elementary Reversible Gates (`NOT`, `CNOT`, `Toffoli`) in `Cslib.Quantum.Circuit` -/

/-- Elementary 1-, 2-, and 3-qubit gates (`NOT`, `CNOT`, `Toffoli`) from `CslibFrontier`. -/
inductive IsElementaryGate {n : ℕ} : Cslib.Quantum.PlacedGate n → Prop
  | not (w : Fin 1 ↪ Fin n) : IsElementaryGate ⟨1, Cslib.Quantum.Gate.not, w⟩
  | cnot (w : Fin 2 ↪ Fin n) : IsElementaryGate ⟨2, Cslib.Quantum.Gate.cnot, w⟩
  | toffoli (w : Fin 3 ↪ Fin n) : IsElementaryGate ⟨3, Cslib.Quantum.Gate.toffoli, w⟩

private def mkNotWires {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ ↦ t, fun i j _ ↦ Subsingleton.elim i j⟩

private def mkCnotWires {n : ℕ} (c t : Fin n) (hct : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hct
    · exact absurd hij.symm hct
    · rfl⟩

private def mkToffoliWires {n : ℕ} (c₁ c₂ t : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) : Fin 3 ↪ Fin n :=
  ⟨![c₁, c₂, t], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h12
    · exact absurd hij h1t
    · exact absurd hij.symm h12
    · rfl
    · exact absurd hij h2t
    · exact absurd hij.symm h1t
    · exact absurd hij.symm h2t
    · rfl⟩

/-- Place `Gate.not` on wire `t`. -/
noncomputable def mkNot {n : ℕ} (t : Fin n) : Cslib.Quantum.PlacedGate n :=
  ⟨1, Cslib.Quantum.Gate.not, mkNotWires t⟩

/-- Place `Gate.cnot` with control wire `c` and target wire `t`. -/
noncomputable def mkCnot {n : ℕ} (c t : Fin n) (hct : c ≠ t) : Cslib.Quantum.PlacedGate n :=
  ⟨2, Cslib.Quantum.Gate.cnot, mkCnotWires c t hct⟩

/-- Place `Gate.toffoli` with control wires `c₁, c₂` and target wire `t`. -/
noncomputable def mkToffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) : Cslib.Quantum.PlacedGate n :=
  ⟨3, Cslib.Quantum.Gate.toffoli, mkToffoliWires c₁ c₂ t h12 h1t h2t⟩

/-- `mkNot` is elementary. -/
theorem isElementaryGate_mkNot {n : ℕ} (t : Fin n) : IsElementaryGate (mkNot t) :=
  IsElementaryGate.not _

/-- `mkCnot` is elementary. -/
theorem isElementaryGate_mkCnot {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    IsElementaryGate (mkCnot c t hct) :=
  IsElementaryGate.cnot _

/-- `mkToffoli` is elementary. -/
theorem isElementaryGate_mkToffoli {n : ℕ} (c₁ c₂ t : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    IsElementaryGate (mkToffoli c₁ c₂ t h12 h1t h2t) :=
  IsElementaryGate.toffoli _

private lemma not_involutive :
    Function.Involutive (fun y : Fin 1 → Bool ↦ fun _ : Fin 1 ↦ !(y 0)) :=
  fun x ↦ by funext i; fin_cases i; simp

private lemma cnot_involutive :
    Function.Involutive (fun y : Fin 2 → Bool ↦ Function.update y 1 (y 1 ^^ y 0)) :=
  fun x ↦ by funext i; fin_cases i <;> simp [Function.update]

private lemma toffoli_involutive :
    Function.Involutive (fun y : Fin 3 → Bool ↦ Function.update y 2 (y 2 ^^ (y 0 && y 1))) :=
  fun x ↦ by funext i; fin_cases i <;> simp [Function.update]

/-- Action of `mkNot t` on computational basis states. -/
theorem mkNot_eval_ket {n : ℕ} (t : Fin n) (x : Fin n → Bool) :
    (mkNot t).eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x t (!(x t))) := by
  let w : Fin 1 ↪ Fin n := mkNotWires t
  let σ : Equiv.Perm (Fin 1 → Bool) := not_involutive.toPerm _
  change (Cslib.Quantum.PlacedGate.mk 1 (Cslib.Quantum.Gate.ofPerm σ) w).eval _ = _
  rw [Cslib.Quantum.PlacedGate.eval_ofPerm_ket]
  congr 1
  ext j
  by_cases hj : j = t
  · subst hj
    have h0 := Cslib.Quantum.splitEquiv_symm_apply_wire w (σ (x ∘ w))
      (Cslib.Quantum.splitEquiv w x).2 0
    have hw0 : w 0 = j := rfl
    simpa [hw0, σ, Function.update] using h0
  · have hnot : ¬ ∃ i : Fin 1, w i = j := by
      rintro ⟨i, hi⟩
      exact hj hi.symm
    have h1 := Cslib.Quantum.splitEquiv_symm_apply_of_not w (σ (x ∘ w))
      (Cslib.Quantum.splitEquiv w x).2 j hnot
    simpa [Cslib.Quantum.splitEquiv_apply_snd, Function.update, hj] using h1

/-- Action of `mkCnot c t` on computational basis states. -/
theorem mkCnot_eval_ket {n : ℕ} (c t : Fin n) (hct : c ≠ t) (x : Fin n → Bool) :
    (mkCnot c t hct).eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x t (x t ^^ x c)) := by
  let w : Fin 2 ↪ Fin n := mkCnotWires c t hct
  let σ : Equiv.Perm (Fin 2 → Bool) := cnot_involutive.toPerm _
  change (Cslib.Quantum.PlacedGate.mk 2 (Cslib.Quantum.Gate.ofPerm σ) w).eval _ = _
  rw [Cslib.Quantum.PlacedGate.eval_ofPerm_ket]
  congr 1
  ext j
  have hw0 : w 0 = c := rfl
  have hw1 : w 1 = t := rfl
  by_cases hjt : j = t
  · subst hjt
    have h1 := Cslib.Quantum.splitEquiv_symm_apply_wire w (σ (x ∘ w))
      (Cslib.Quantum.splitEquiv w x).2 1
    simpa [hw0, hw1, σ, Function.update] using h1
  · by_cases hjc : j = c
    · subst hjc
      have h0 := Cslib.Quantum.splitEquiv_symm_apply_wire w (σ (x ∘ w))
        (Cslib.Quantum.splitEquiv w x).2 0
      simpa [hw0, hw1, σ, Function.update, hjt] using h0
    · have hnot : ¬ ∃ i : Fin 2, w i = j := by
        rintro ⟨i, hi⟩
        fin_cases i
        · exact hjc hi.symm
        · exact hjt hi.symm
      have h2 := Cslib.Quantum.splitEquiv_symm_apply_of_not w (σ (x ∘ w))
        (Cslib.Quantum.splitEquiv w x).2 j hnot
      simpa [Cslib.Quantum.splitEquiv_apply_snd, Function.update, hjt] using h2

/-- Action of `mkToffoli c₁ c₂ t` on computational basis states. -/
theorem mkToffoli_eval_ket {n : ℕ} (c₁ c₂ t : Fin n)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (x : Fin n → Bool) :
    (mkToffoli c₁ c₂ t h12 h1t h2t).eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket (Function.update x t (x t ^^ (x c₁ && x c₂))) := by
  let w : Fin 3 ↪ Fin n := mkToffoliWires c₁ c₂ t h12 h1t h2t
  let σ : Equiv.Perm (Fin 3 → Bool) := toffoli_involutive.toPerm _
  change (Cslib.Quantum.PlacedGate.mk 3 (Cslib.Quantum.Gate.ofPerm σ) w).eval _ = _
  rw [Cslib.Quantum.PlacedGate.eval_ofPerm_ket]
  congr 1
  ext j
  have hw0 : w 0 = c₁ := rfl
  have hw1 : w 1 = c₂ := rfl
  have hw2 : w 2 = t := rfl
  by_cases hjt : j = t
  · subst hjt
    have h2 := Cslib.Quantum.splitEquiv_symm_apply_wire w (σ (x ∘ w))
      (Cslib.Quantum.splitEquiv w x).2 2
    simpa [hw0, hw1, hw2, σ, Function.update] using h2
  · by_cases hj1 : j = c₁
    · subst hj1
      have h0 := Cslib.Quantum.splitEquiv_symm_apply_wire w (σ (x ∘ w))
        (Cslib.Quantum.splitEquiv w x).2 0
      simpa [hw0, hw1, hw2, σ, Function.update, hjt] using h0
    · by_cases hj2 : j = c₂
      · subst hj2
        have h1 := Cslib.Quantum.splitEquiv_symm_apply_wire w (σ (x ∘ w))
          (Cslib.Quantum.splitEquiv w x).2 1
        simpa [hw0, hw1, hw2, σ, Function.update, hjt] using h1
      · have hnot : ¬ ∃ i : Fin 3, w i = j := by
          rintro ⟨i, hi⟩
          fin_cases i
          · exact hj1 hi.symm
          · exact hj2 hi.symm
          · exact hjt hi.symm
        have h3 := Cslib.Quantum.splitEquiv_symm_apply_of_not w (σ (x ∘ w))
          (Cslib.Quantum.splitEquiv w x).2 j hnot
        simpa [Cslib.Quantum.splitEquiv_apply_snd, Function.update, hjt] using h3

private lemma placedGate_eval_involutive {n : ℕ} {g : Cslib.Quantum.PlacedGate n}
    (hg : IsElementaryGate g) (ψ : Cslib.Quantum.Qubits n) :
    g.eval (g.eval ψ) = ψ := by
  cases hg with
  | not w =>
    have hgt : (⟨1, Cslib.Quantum.Gate.not, w⟩ : Cslib.Quantum.PlacedGate n) = mkNot (w 0) := by
      congr 1; ext i; fin_cases i; rfl
    rw [hgt]
    let f : (Fin n → Bool) → Fin n → Bool := fun x ↦ Function.update x (w 0) (!(x (w 0)))
    have hf : Function.Involutive f := by
      intro x; ext j
      by_cases hj : j = w 0
      · subst hj; simp [f]
      · simp [f, hj]
    ext y
    rw [Cslib.Quantum.PlacedGate.eval_apply_of_involutive (mkNot (w 0)) hf (mkNot_eval_ket (w 0)),
      Cslib.Quantum.PlacedGate.eval_apply_of_involutive (mkNot (w 0)) hf (mkNot_eval_ket (w 0)),
      hf y]
  | cnot w =>
    have hne : w 0 ≠ w 1 := fun h ↦ absurd (w.injective h) (by decide)
    have hgt : (⟨2, Cslib.Quantum.Gate.cnot, w⟩ : Cslib.Quantum.PlacedGate n) =
        mkCnot (w 0) (w 1) hne := by
      congr 1; ext i; fin_cases i <;> rfl
    rw [hgt]
    let f : (Fin n → Bool) → Fin n → Bool :=
      fun x ↦ Function.update x (w 1) (x (w 1) ^^ x (w 0))
    have hf : Function.Involutive f := by
      intro x; ext j
      by_cases hj : j = w 1
      · subst hj; simp [f, hne]
      · simp [f, hj]
    ext y
    rw [Cslib.Quantum.PlacedGate.eval_apply_of_involutive (mkCnot (w 0) (w 1) hne) hf
        (mkCnot_eval_ket (w 0) (w 1) hne),
      Cslib.Quantum.PlacedGate.eval_apply_of_involutive (mkCnot (w 0) (w 1) hne) hf
        (mkCnot_eval_ket (w 0) (w 1) hne),
      hf y]
  | toffoli w =>
    have h12 : w 0 ≠ w 1 := fun h ↦ absurd (w.injective h) (by decide)
    have h1t : w 0 ≠ w 2 := fun h ↦ absurd (w.injective h) (by decide)
    have h2t : w 1 ≠ w 2 := fun h ↦ absurd (w.injective h) (by decide)
    have hgt : (⟨3, Cslib.Quantum.Gate.toffoli, w⟩ : Cslib.Quantum.PlacedGate n) =
        mkToffoli (w 0) (w 1) (w 2) h12 h1t h2t := by
      congr 1; ext i; fin_cases i <;> rfl
    rw [hgt]
    let f : (Fin n → Bool) → Fin n → Bool :=
      fun x ↦ Function.update x (w 2) (x (w 2) ^^ (x (w 0) && x (w 1)))
    have hf : Function.Involutive f := by
      intro x; ext j
      by_cases hj : j = w 2
      · subst hj; simp [f, h1t, h2t]
      · simp [f, hj]
    ext y
    rw [Cslib.Quantum.PlacedGate.eval_apply_of_involutive (mkToffoli (w 0) (w 1) (w 2) h12 h1t h2t)
        hf (mkToffoli_eval_ket (w 0) (w 1) (w 2) h12 h1t h2t),
      Cslib.Quantum.PlacedGate.eval_apply_of_involutive (mkToffoli (w 0) (w 1) (w 2) h12 h1t h2t)
        hf (mkToffoli_eval_ket (w 0) (w 1) (w 2) h12 h1t h2t),
      hf y]

/-- Reversing an elementary `{NOT, CNOT, Toffoli}` circuit computes its exact inverse. -/
theorem circuit_eval_reverse_eval {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (hC : ∀ g ∈ C, IsElementaryGate g) (ψ : Cslib.Quantum.Qubits n) :
    Cslib.Quantum.Circuit.eval C.reverse (Cslib.Quantum.Circuit.eval C ψ) = ψ := by
  induction C generalizing ψ with
  | nil => simp [Cslib.Quantum.Circuit.eval_nil]
  | cons g C' ih =>
    rw [Cslib.Quantum.Circuit.eval_cons, List.reverse_cons, Cslib.Quantum.Circuit.eval_append,
      ih (fun h hh ↦ hC h (List.mem_cons_of_mem g hh)),
      Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil]
    exact placedGate_eval_involutive (hC g (List.mem_cons_self ..)) ψ

/-- Reversing an elementary circuit preserves the `IsElementaryGate` property. -/
theorem isElementary_reverse {n : ℕ} (C : Cslib.Quantum.Circuit n)
    (hC : ∀ g ∈ C, IsElementaryGate g) :
    ∀ g ∈ C.reverse, IsElementaryGate g := by
  intro g hg
  exact hC g (List.mem_reverse.mp hg)

/-- Embed a circuit on `m` qubits into `n` qubits along an injection `embed : Fin m ↪ Fin n`. -/
def liftPlacedGate {m n : ℕ} (embed : Fin m ↪ Fin n)
    (g : Cslib.Quantum.PlacedGate m) : Cslib.Quantum.PlacedGate n :=
  ⟨g.arity, g.gate, g.wires.trans embed⟩

/-- Embed a circuit `C : Circuit m` into `Circuit n` along `embed : Fin m ↪ Fin n`. -/
def liftCircuit {m n : ℕ} (embed : Fin m ↪ Fin n) (C : Cslib.Quantum.Circuit m) :
    Cslib.Quantum.Circuit n :=
  C.map (liftPlacedGate embed)

/-- Lifting preserves gate count. -/
@[simp]
theorem liftCircuit_length {m n : ℕ} (embed : Fin m ↪ Fin n) (C : Cslib.Quantum.Circuit m) :
    (liftCircuit embed C).length = C.length := by
  simp [liftCircuit]

/-- Lifting preserves `IsElementaryGate`. -/
theorem isElementary_liftCircuit {m n : ℕ} (embed : Fin m ↪ Fin n)
    (C : Cslib.Quantum.Circuit m) (hC : ∀ g ∈ C, IsElementaryGate g) :
    ∀ g ∈ liftCircuit embed C, IsElementaryGate g := by
  intro g hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  cases hC g₀ hg₀ with
  | not w => exact IsElementaryGate.not (w.trans embed)
  | cnot w => exact IsElementaryGate.cnot (w.trans embed)
  | toffoli w => exact IsElementaryGate.toffoli (w.trans embed)

private lemma ket_injective {k : ℕ} {u v : Fin k → Bool}
    (h : Cslib.Quantum.ket u = Cslib.Quantum.ket v) : u = v := by
  have h0 := congrArg (fun ψ : Cslib.Quantum.Qubits k ↦ ψ.ofLp u) h
  simp only [Cslib.Quantum.ket_apply, ↓reduceIte] at h0
  by_contra hne
  simp [hne] at h0

private lemma liftPlacedGate_eval_ket {m n : ℕ} (embed : Fin m ↪ Fin n)
    (g : Cslib.Quantum.PlacedGate m) (hg : IsElementaryGate g)
    (x : Fin n → Bool) (y : Fin m → Bool)
    (heval : g.eval (Cslib.Quantum.ket (x ∘ embed)) = Cslib.Quantum.ket y) :
    (liftPlacedGate embed g).eval (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket ((Cslib.Quantum.splitEquiv embed).symm
        (y, (Cslib.Quantum.splitEquiv embed x).2)) := by
  cases hg with
  | not w =>
    have h1 : (⟨1, Cslib.Quantum.Gate.not, w⟩ : Cslib.Quantum.PlacedGate m) = mkNot (w 0) := by
      congr 1; ext i; fin_cases i; rfl
    have h2 : liftPlacedGate embed ⟨1, Cslib.Quantum.Gate.not, w⟩ = mkNot (embed (w 0)) := by
      simp only [liftPlacedGate, mkNot]; congr 1; ext i; fin_cases i; rfl
    rw [h1, mkNot_eval_ket] at heval
    have hy := ket_injective heval
    rw [h2, mkNot_eval_ket]
    congr 1; ext j
    by_cases hj : ∃ i, embed i = j
    · rcases hj with ⟨i, rfl⟩
      rw [Cslib.Quantum.splitEquiv_symm_apply_wire, ← hy]
      by_cases hi : i = w 0
      · subst hi; simp [Function.update]
      · simp [Function.update, hi, embed.injective.ne hi]
    · rw [Cslib.Quantum.splitEquiv_symm_apply_of_not _ _ _ j hj,
        Cslib.Quantum.splitEquiv_apply_snd]
      have hne : j ≠ embed (w 0) := fun h ↦ hj ⟨w 0, h.symm⟩
      simp [Function.update, hne]
  | cnot w =>
    have hne : w 0 ≠ w 1 := fun h ↦ absurd (w.injective h) (by decide)
    have hne' : embed (w 0) ≠ embed (w 1) := embed.injective.ne hne
    have h1 : (⟨2, Cslib.Quantum.Gate.cnot, w⟩ : Cslib.Quantum.PlacedGate m) =
        mkCnot (w 0) (w 1) hne := by
      congr 1; ext i; fin_cases i <;> rfl
    have h2 : liftPlacedGate embed ⟨2, Cslib.Quantum.Gate.cnot, w⟩ =
        mkCnot (embed (w 0)) (embed (w 1)) hne' := by
      simp only [liftPlacedGate, mkCnot]; congr 1; ext i; fin_cases i <;> rfl
    rw [h1, mkCnot_eval_ket] at heval
    have hy := ket_injective heval
    rw [h2, mkCnot_eval_ket]
    congr 1; ext j
    by_cases hj : ∃ i, embed i = j
    · rcases hj with ⟨i, rfl⟩
      rw [Cslib.Quantum.splitEquiv_symm_apply_wire, ← hy]
      by_cases hi : i = w 1
      · subst hi; simp [Function.update]
      · simp [Function.update, hi, embed.injective.ne hi]
    · rw [Cslib.Quantum.splitEquiv_symm_apply_of_not _ _ _ j hj,
        Cslib.Quantum.splitEquiv_apply_snd]
      have hne2 : j ≠ embed (w 1) := fun h ↦ hj ⟨w 1, h.symm⟩
      simp [Function.update, hne2]
  | toffoli w =>
    have h12 : w 0 ≠ w 1 := fun h ↦ absurd (w.injective h) (by decide)
    have h1t : w 0 ≠ w 2 := fun h ↦ absurd (w.injective h) (by decide)
    have h2t : w 1 ≠ w 2 := fun h ↦ absurd (w.injective h) (by decide)
    have h12' : embed (w 0) ≠ embed (w 1) := embed.injective.ne h12
    have h1t' : embed (w 0) ≠ embed (w 2) := embed.injective.ne h1t
    have h2t' : embed (w 1) ≠ embed (w 2) := embed.injective.ne h2t
    have h1 : (⟨3, Cslib.Quantum.Gate.toffoli, w⟩ : Cslib.Quantum.PlacedGate m) =
        mkToffoli (w 0) (w 1) (w 2) h12 h1t h2t := by
      congr 1; ext i; fin_cases i <;> rfl
    have h2 : liftPlacedGate embed ⟨3, Cslib.Quantum.Gate.toffoli, w⟩ =
        mkToffoli (embed (w 0)) (embed (w 1)) (embed (w 2)) h12' h1t' h2t' := by
      simp only [liftPlacedGate, mkToffoli]; congr 1; ext i; fin_cases i <;> rfl
    rw [h1, mkToffoli_eval_ket] at heval
    have hy := ket_injective heval
    rw [h2, mkToffoli_eval_ket]
    congr 1; ext j
    by_cases hj : ∃ i, embed i = j
    · rcases hj with ⟨i, rfl⟩
      rw [Cslib.Quantum.splitEquiv_symm_apply_wire, ← hy]
      by_cases hi : i = w 2
      · subst hi; simp [Function.update]
      · simp [Function.update, hi, embed.injective.ne hi]
    · rw [Cslib.Quantum.splitEquiv_symm_apply_of_not _ _ _ j hj,
        Cslib.Quantum.splitEquiv_apply_snd]
      have hne3 : j ≠ embed (w 2) := fun h ↦ hj ⟨w 2, h.symm⟩
      simp [Function.update, hne3]

private lemma placedGate_eval_ket_exists {n : ℕ} {g : Cslib.Quantum.PlacedGate n}
    (hg : IsElementaryGate g) (x : Fin n → Bool) :
    ∃ y : Fin n → Bool, g.eval (Cslib.Quantum.ket x) = Cslib.Quantum.ket y := by
  cases hg with
  | not w =>
    have h1 : (⟨1, Cslib.Quantum.Gate.not, w⟩ : Cslib.Quantum.PlacedGate n) = mkNot (w 0) := by
      congr 1; ext i; fin_cases i; rfl
    rw [h1, mkNot_eval_ket]; exact ⟨_, rfl⟩
  | cnot w =>
    have hne : w 0 ≠ w 1 := fun h ↦ absurd (w.injective h) (by decide)
    have h1 : (⟨2, Cslib.Quantum.Gate.cnot, w⟩ : Cslib.Quantum.PlacedGate n) =
        mkCnot (w 0) (w 1) hne := by
      congr 1; ext i; fin_cases i <;> rfl
    rw [h1, mkCnot_eval_ket]; exact ⟨_, rfl⟩
  | toffoli w =>
    have h12 : w 0 ≠ w 1 := fun h ↦ absurd (w.injective h) (by decide)
    have h1t : w 0 ≠ w 2 := fun h ↦ absurd (w.injective h) (by decide)
    have h2t : w 1 ≠ w 2 := fun h ↦ absurd (w.injective h) (by decide)
    have h1 : (⟨3, Cslib.Quantum.Gate.toffoli, w⟩ : Cslib.Quantum.PlacedGate n) =
        mkToffoli (w 0) (w 1) (w 2) h12 h1t h2t := by
      congr 1; ext i; fin_cases i <;> rfl
    rw [h1, mkToffoli_eval_ket]; exact ⟨_, rfl⟩

/-- Basis-state semantics of `liftCircuit embed C` for an elementary circuit `C`. -/
theorem liftCircuit_eval_ket {m n : ℕ} (embed : Fin m ↪ Fin n)
    (C : Cslib.Quantum.Circuit m) (hC : ∀ g ∈ C, IsElementaryGate g)
    (x : Fin n → Bool) (y : Fin m → Bool)
    (heval : Cslib.Quantum.Circuit.eval C (Cslib.Quantum.ket (x ∘ embed)) = Cslib.Quantum.ket y) :
    Cslib.Quantum.Circuit.eval (liftCircuit embed C) (Cslib.Quantum.ket x) =
      Cslib.Quantum.ket ((Cslib.Quantum.splitEquiv embed).symm
        (y, (Cslib.Quantum.splitEquiv embed x).2)) := by
  induction C generalizing x with
  | nil =>
    simp only [liftCircuit, List.map_nil, Cslib.Quantum.Circuit.eval_nil] at heval ⊢
    have hy : x ∘ embed = y := ket_injective heval
    congr 1; ext j
    by_cases hj : ∃ i, embed i = j
    · rcases hj with ⟨i, rfl⟩
      rw [Cslib.Quantum.splitEquiv_symm_apply_wire, ← hy]; rfl
    · rw [Cslib.Quantum.splitEquiv_symm_apply_of_not _ _ _ j hj,
        Cslib.Quantum.splitEquiv_apply_snd]
  | cons g C' ih =>
    simp only [liftCircuit, List.map_cons, Cslib.Quantum.Circuit.eval_cons] at heval ⊢
    have hg := hC g (List.mem_cons_self ..)
    obtain ⟨z, hz⟩ := placedGate_eval_ket_exists hg (x ∘ embed)
    rw [hz] at heval
    rw [liftPlacedGate_eval_ket embed g hg x z hz]
    let x' : Fin n → Bool :=
      (Cslib.Quantum.splitEquiv embed).symm (z, (Cslib.Quantum.splitEquiv embed x).2)
    have hx'1 : x' ∘ embed = z := by
      ext i; exact Cslib.Quantum.splitEquiv_symm_apply_wire embed z _ i
    have hx'2 : (Cslib.Quantum.splitEquiv embed x').2 = (Cslib.Quantum.splitEquiv embed x).2 := by
      ext ⟨j, hj⟩
      exact Cslib.Quantum.splitEquiv_symm_apply_of_not embed z _ j hj
    have ih' := ih (fun h hh ↦ hC h (List.mem_cons_of_mem g hh)) x' (by rw [hx'1]; exact heval)
    rw [hx'2] at ih'
    exact ih'

/-! ### Explicit `3b`-Gate Controlled Quantum Incrementer (`main.tex:440`) -/

/-- Control wire `0` of `ctrlIncCircuit b`. -/
def incCtrlWire (b : ℕ) : Fin (2 * b + 1) := ⟨0, by omega⟩

/-- Counter bit wire `i : Fin b` inside `ctrlIncCircuit b`. -/
def incDataWire (b : ℕ) (i : Fin b) : Fin (2 * b + 1) := ⟨1 + i.1, by omega⟩

/-- Carry ancilla wire `i : Fin b` inside `ctrlIncCircuit b`. -/
def incCarryWire (b : ℕ) (i : Fin b) : Fin (2 * b + 1) := ⟨1 + b + i.1, by omega⟩

/-- Value of `incCtrlWire`. -/
@[simp]
theorem incCtrlWire_val (b : ℕ) : (incCtrlWire b : ℕ) = 0 := by rfl

/-- Value of `incDataWire`. -/
@[simp]
theorem incDataWire_val (b : ℕ) (i : Fin b) : (incDataWire b i : ℕ) = 1 + i.1 := by rfl

/-- Value of `incCarryWire`. -/
@[simp]
theorem incCarryWire_val (b : ℕ) (i : Fin b) : (incCarryWire b i : ℕ) = 1 + b + i.1 := by rfl

/-- Pack `(u, x, c)` onto the `2 * b + 1` wires of `ctrlIncCircuit b`. -/
def packIncState (b : ℕ) (u : Bool) (x c : Fin b → Bool) : Fin (2 * b + 1) → Bool :=
  fun k ↦
    if h0 : k.1 = 0 then u
    else if h1 : k.1 ≤ b then x ⟨k.1 - 1, by omega⟩
    else c ⟨k.1 - 1 - b, by omega⟩

/-- Value of `packIncState` on the control wire. -/
theorem packIncState_ctrl (b : ℕ) (u : Bool) (x c : Fin b → Bool) :
    packIncState b u x c (incCtrlWire b) = u := by
  simp [packIncState, incCtrlWire]

/-- Value of `packIncState` on a counter data wire. -/
theorem packIncState_data (b : ℕ) (u : Bool) (x c : Fin b → Bool) (i : Fin b) :
    packIncState b u x c (incDataWire b i) = x i := by
  have h2 : 1 + i.1 ≤ b := by omega
  simp [packIncState, incDataWire, h2]

/-- Value of `packIncState` on a carry ancilla wire. -/
theorem packIncState_carry (b : ℕ) (u : Bool) (x c : Fin b → Bool) (i : Fin b) :
    packIncState b u x c (incCarryWire b i) = c i := by
  have h2 : ¬ (1 + b + i.1 ≤ b) := by omega
  have h3 : 1 + b + i.1 - 1 - b = i.1 := by omega
  simp [packIncState, incCarryWire, h2, h3]

private lemma packIncState_update_data (b : ℕ) (u : Bool) (x c : Fin b → Bool)
    (i : Fin b) (v : Bool) :
    Function.update (packIncState b u x c) (incDataWire b i) v =
      packIncState b u (Function.update x i v) c := by
  ext k
  by_cases hik : k = incDataWire b i
  · subst hik
    rw [Function.update_self, packIncState_data, Function.update_self]
  · rw [Function.update_of_ne hik]
    by_cases h0 : k.1 = 0
    · simp [packIncState, h0]
    · by_cases h1 : k.1 ≤ b
      · have hne_idx : (⟨k.1 - 1, by omega⟩ : Fin b) ≠ i := by
          intro h
          apply hik
          apply Fin.ext
          have hv : k.1 - 1 = i.1 := congrArg Fin.val h
          change k.1 = 1 + i.1
          omega
        simp [packIncState, h0, h1, Function.update_of_ne hne_idx]
      · simp [packIncState, h0, h1]

private lemma packIncState_update_carry (b : ℕ) (u : Bool) (x c : Fin b → Bool)
    (i : Fin b) (v : Bool) :
    Function.update (packIncState b u x c) (incCarryWire b i) v =
      packIncState b u x (Function.update c i v) := by
  ext k
  by_cases hik : k = incCarryWire b i
  · subst hik
    rw [Function.update_self, packIncState_carry, Function.update_self]
  · rw [Function.update_of_ne hik]
    by_cases h0 : k.1 = 0
    · simp [packIncState, h0]
    · by_cases h1 : k.1 ≤ b
      · simp [packIncState, h0, h1]
      · have hne_idx : (⟨k.1 - 1 - b, by omega⟩ : Fin b) ≠ i := by
          intro h
          apply hik
          apply Fin.ext
          have hv : k.1 - 1 - b = i.1 := congrArg Fin.val h
          change k.1 = 1 + b + i.1
          omega
        simp [packIncState, h0, h1, Function.update_of_ne hne_idx]

/-- Carry-in boolean at bit position `i`: true iff `u = true` and all lower bits `j < i` are `1`. -/
private def carryBit {b : ℕ} (u : Bool) (x : Fin b → Bool) (i : ℕ) : Bool :=
  u && decide (∀ j : Fin b, j.1 < i → x j = true)

private lemma carryBit_zero {b : ℕ} (u : Bool) (x : Fin b → Bool) :
    carryBit u x 0 = u := by
  simp [carryBit]

private lemma carryBit_succ {b : ℕ} (u : Bool) (x : Fin b → Bool) (i : Fin b) :
    carryBit u x (i.1 + 1) = (carryBit u x i.1 && x i) := by
  cases u with
  | false => simp [carryBit]
  | true =>
    simp only [carryBit, Bool.true_and]
    by_cases hall : ∀ j : Fin b, j.1 < i.1 → x j = true
    · cases hxi : x i
      · simp only [Bool.and_false]
        exact decide_eq_false fun h ↦ by
          have h1 := h i (Nat.lt_succ_self i.1)
          rw [hxi] at h1
          cases h1
      · rw [decide_eq_true hall, Bool.and_true]
        refine decide_eq_true fun (j : Fin b) (hj : j.1 < i.1 + 1) ↦ ?_
        by_cases hje : j.1 = i.1
        · rw [Fin.ext hje, hxi]
        · exact hall j (by omega)
    · rw [decide_eq_false hall, Bool.false_and]
      exact decide_eq_false fun h ↦ hall fun j hj ↦ h j (by omega)

private lemma incPerm_eq_xor_carry {b : ℕ} (x : Fin b → Bool) :
    incPerm b x = fun i ↦ x i ^^ carryBit true x i.1 := by
  have hbits : bitsToNat (fun i : Fin b ↦ x i ^^ carryBit true x i.1) =
      (bitsToNat x + 1) % 2 ^ b := by
    induction b with
    | zero =>
      rw [bitsToNat_zero_dim, bitsToNat_zero_dim]
      rfl
    | succ b ih =>
      rw [bitsToNat_succ, bitsToNat_succ]
      cases hx0 : x 0 with
      | false =>
        have htail : (fun i : Fin b ↦ (x i.succ ^^ carryBit true x i.succ.1)) =
            (fun i : Fin b ↦ x i.succ) := by
          ext i
          have hc : carryBit true x (i.1 + 1) = false := by
            simp only [carryBit, Bool.true_and]
            exact decide_eq_false fun h ↦ by
              have h0 := h 0 (Nat.succ_pos i.1)
              rw [hx0] at h0
              cases h0
          rw [Fin.val_succ, hc]
          simp
        rw [Fin.val_zero, carryBit_zero, htail]
        simp only [Bool.false_xor, ↓reduceIte, Bool.false_eq_true, zero_add]
        have hlt := bitsToNat_lt (fun i : Fin b ↦ x i.succ)
        rw [pow_succ', Nat.mod_eq_of_lt (by omega)]
        omega
      | true =>
        have htail : (fun i : Fin b ↦ (x i.succ ^^ carryBit true x i.succ.1)) =
            (fun i : Fin b ↦ x i.succ ^^ carryBit true (fun j : Fin b ↦ x j.succ) i.1) := by
          ext i
          congr 1
          simp only [carryBit, Bool.true_and]
          apply decide_eq_decide.mpr
          constructor
          · intro h j hj
            exact h j.succ (Nat.succ_lt_succ hj)
          · intro h j hj
            cases j using Fin.cases with
            | zero => exact hx0
            | succ j' => exact h j' (Nat.lt_of_succ_lt_succ hj)
        rw [Fin.val_zero, carryBit_zero, htail, ih (fun j : Fin b ↦ x j.succ)]
        simp only [Bool.true_xor, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          zero_add, pow_succ']
        have hmul : 2 * ((bitsToNat (fun i : Fin b ↦ x i.succ) + 1) % 2 ^ b) =
            (2 * (bitsToNat (fun i : Fin b ↦ x i.succ) + 1)) % (2 * 2 ^ b) :=
          (Nat.mul_mod_mul_left 2 _ (2 ^ b)).symm
        rw [hmul]
        congr 1
        omega
  have h1 := congrArg (natToBits b) hbits
  rw [natToBits_bitsToNat] at h1
  have h2 := congrArg (natToBits b) (bitsToNat_incPerm b x)
  rw [natToBits_bitsToNat] at h2
  exact h2.trans h1.symm

/-- Forward carry propagation chain `Toffoli(carry i, data i, carry (i+1))` for `0 ≤ i < k`. -/
private noncomputable def forwardCarries (b : ℕ) :
    (k : ℕ) → k < b → Cslib.Quantum.Circuit (2 * b + 1)
  | 0, _ => []
  | k + 1, hk =>
      forwardCarries b k (by omega) ++
        [mkToffoli
          (incCarryWire b ⟨k, by omega⟩)
          (incDataWire b ⟨k, by omega⟩)
          (incCarryWire b ⟨k + 1, hk⟩)
          (by intro h; have hv := congrArg Fin.val h; simp [incCarryWire, incDataWire] at hv; omega)
          (by intro h; have hv := congrArg Fin.val h; simp [incCarryWire] at hv)
          (by
            intro h; have hv := congrArg Fin.val h
            simp [incCarryWire, incDataWire] at hv; omega)]

private lemma forwardCarries_length (b : ℕ) : ∀ (k : ℕ) (hk : k < b),
    (forwardCarries b k hk).length = k
  | 0, _ => rfl
  | k + 1, hk => by
    simp [forwardCarries, forwardCarries_length b k (by omega)]

private lemma forwardCarries_elementary (b : ℕ) : ∀ (k : ℕ) (hk : k < b),
    ∀ g ∈ forwardCarries b k hk, IsElementaryGate g
  | 0, _, _, hg => nomatch hg
  | k + 1, hk, g, hg => by
    simp only [forwardCarries, List.mem_append, List.mem_singleton] at hg
    rcases hg with h1 | rfl
    · exact forwardCarries_elementary b k (by omega) g h1
    · exact isElementaryGate_mkToffoli ..

private lemma forwardCarries_eval (b : ℕ) (u : Bool) (x : Fin b → Bool) :
    ∀ (k : ℕ) (hk : k < b),
      Cslib.Quantum.Circuit.eval (forwardCarries b k hk)
        (Cslib.Quantum.ket (packIncState b u x (fun j ↦ if j.1 = 0 then u else false))) =
      Cslib.Quantum.ket
        (packIncState b u x (fun j ↦ if j.1 ≤ k then carryBit u x j.1 else false))
  | 0, _ => by
    simp only [forwardCarries, Cslib.Quantum.Circuit.eval_nil]
    congr 2; ext j
    by_cases hj : j.1 = 0
    · simp [hj, carryBit_zero]
    · have hnot : ¬ (j.1 ≤ 0) := by omega
      simp [hj, hnot]
  | k + 1, hk => by
    rw [forwardCarries, Cslib.Quantum.Circuit.eval_append, forwardCarries_eval b u x k (by omega),
      Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil, mkToffoli_eval_ket]
    rw [packIncState_carry, packIncState_carry, packIncState_data, packIncState_update_carry]
    congr 2; ext j
    by_cases hj : j = ⟨k + 1, hk⟩
    · subst hj
      have hnot : ¬ (k + 1 ≤ k) := by omega
      have hsucc := carryBit_succ u x ⟨k, by omega⟩
      simp [Function.update, hnot, ← hsucc]
    · have hne : j.1 ≠ k + 1 := fun h ↦ hj (Fin.ext h)
      have hiff : (j.1 ≤ k) ↔ (j.1 ≤ k + 1) := by omega
      simp [Function.update, hj, hiff]

/-- Backward uncomputation + bit-flip chain for `i = k - 1` down to `0`. -/
private noncomputable def backwardUncompute (b : ℕ) :
    (k : ℕ) → k < b → Cslib.Quantum.Circuit (2 * b + 1)
  | 0, _ => []
  | k + 1, hk =>
      [mkToffoli
          (incCarryWire b ⟨k, by omega⟩)
          (incDataWire b ⟨k, by omega⟩)
          (incCarryWire b ⟨k + 1, hk⟩)
          (by intro h; have hv := congrArg Fin.val h; simp [incCarryWire, incDataWire] at hv; omega)
          (by intro h; have hv := congrArg Fin.val h; simp [incCarryWire] at hv)
          (by
            intro h; have hv := congrArg Fin.val h
            simp [incCarryWire, incDataWire] at hv; omega),
       mkCnot
          (incCarryWire b ⟨k, by omega⟩)
          (incDataWire b ⟨k, by omega⟩)
          (by
            intro h; have hv := congrArg Fin.val h
            simp [incCarryWire, incDataWire] at hv; omega)]
      ++ backwardUncompute b k (by omega)

private lemma backwardUncompute_length (b : ℕ) : ∀ (k : ℕ) (hk : k < b),
    (backwardUncompute b k hk).length = 2 * k
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [backwardUncompute, List.length_append, List.length_cons, List.length_nil,
      backwardUncompute_length b k (by omega)]
    omega

private lemma backwardUncompute_elementary (b : ℕ) : ∀ (k : ℕ) (hk : k < b),
    ∀ g ∈ backwardUncompute b k hk, IsElementaryGate g
  | 0, _, _, hg => nomatch hg
  | k + 1, hk, g, hg => by
    simp only [backwardUncompute, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with (rfl | rfl) | hrec
    · exact isElementaryGate_mkToffoli ..
    · exact isElementaryGate_mkCnot ..
    · exact backwardUncompute_elementary b k (by omega) g hrec

private lemma backwardUncompute_eval (b : ℕ) (u : Bool) (x : Fin b → Bool) :
    ∀ (k : ℕ) (hk : k < b),
      Cslib.Quantum.Circuit.eval (backwardUncompute b k hk)
        (Cslib.Quantum.ket
          (packIncState b u
            (fun j ↦ if k ≤ j.1 then x j ^^ carryBit u x j.1 else x j)
            (fun j ↦ if j.1 ≤ k then carryBit u x j.1 else false))) =
      Cslib.Quantum.ket
        (packIncState b u
          (fun j ↦ x j ^^ carryBit u x j.1)
          (fun j ↦ if j.1 = 0 then u else false))
  | 0, _ => by
    simp only [backwardUncompute, Cslib.Quantum.Circuit.eval_nil]
    have hx : (fun j : Fin b ↦ if 0 ≤ j.1 then x j ^^ carryBit u x j.1 else x j) =
        (fun j : Fin b ↦ x j ^^ carryBit u x j.1) := by ext j; simp
    have hc : (fun j : Fin b ↦ if j.1 ≤ 0 then carryBit u x j.1 else false) =
        (fun j : Fin b ↦ if j.1 = 0 then u else false) := by
      ext j
      by_cases hj : j.1 = 0
      · simp only [hj, le_refl, ↓reduceIte, carryBit_zero]
      · have hnot : ¬ (j.1 ≤ 0) := by omega
        simp only [hj, hnot, ↓reduceIte]
    rw [hx, hc]
  | k + 1, hk => by
    rw [backwardUncompute, Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_cons,
      Cslib.Quantum.Circuit.eval_cons, Cslib.Quantum.Circuit.eval_nil]
    rw [mkToffoli_eval_ket, packIncState_carry, packIncState_carry, packIncState_data,
      packIncState_update_carry]
    have hlt : ¬ (k + 1 ≤ k) := by omega
    have hsucc := carryBit_succ u x ⟨k, by omega⟩
    have hc_upd : Function.update (fun j : Fin b ↦ if j.1 ≤ k + 1 then carryBit u x j.1 else false)
        ⟨k + 1, hk⟩
        ((if k + 1 ≤ k + 1 then carryBit u x (k + 1) else false) ^^
          ((if k ≤ k + 1 then carryBit u x k else false) &&
            (if k + 1 ≤ k then x ⟨k, by omega⟩ ^^ carryBit u x k else x ⟨k, by omega⟩))) =
        (fun j : Fin b ↦ if j.1 ≤ k then carryBit u x j.1 else false) := by
      ext j
      by_cases hj : j = ⟨k + 1, hk⟩
      · subst hj
        simp [Function.update, hlt, ← hsucc]
      · have hne : j.1 ≠ k + 1 := fun h ↦ hj (Fin.ext h)
        have hiff : (j.1 ≤ k + 1) ↔ (j.1 ≤ k) := by omega
        simp [Function.update, hj, hiff]
    rw [hc_upd, mkCnot_eval_ket, packIncState_carry, packIncState_data, packIncState_update_data]
    have hx_upd :
        Function.update
          (fun j : Fin b ↦ if k + 1 ≤ j.1 then x j ^^ carryBit u x j.1 else x j)
          ⟨k, by omega⟩
          ((if k + 1 ≤ k then x ⟨k, by omega⟩ ^^ carryBit u x k else x ⟨k, by omega⟩) ^^
            (if k ≤ k then carryBit u x k else false)) =
        (fun j : Fin b ↦ if k ≤ j.1 then x j ^^ carryBit u x j.1 else x j) := by
      ext j
      by_cases hj : j = ⟨k, by omega⟩
      · subst hj
        simp [Function.update, hlt]
      · have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h)
        have hiff : (k + 1 ≤ j.1) ↔ (k ≤ j.1) := by omega
        simp [Function.update, hj, hiff]
    rw [hx_upd]
    exact backwardUncompute_eval b u x k (by omega)

/-- Explicit `3b`-gate elementary `{CNOT, Toffoli}` circuit implementing the controlled `b`-bit
quantum incrementer `C(Q_{2^b})` with `b` clean carry ancillas (`main.tex:440`). -/
noncomputable def ctrlIncCircuit : (b : ℕ) → Cslib.Quantum.Circuit (2 * b + 1)
  | 0 => []
  | b + 1 =>
      [mkCnot (incCtrlWire (b + 1)) (incCarryWire (b + 1) 0)
          (by intro h; have hv := congrArg Fin.val h; simp [incCtrlWire, incCarryWire] at hv)]
      ++ forwardCarries (b + 1) b (Nat.lt_succ_self b)
      ++ [mkCnot (incCarryWire (b + 1) ⟨b, Nat.lt_succ_self b⟩)
          (incDataWire (b + 1) ⟨b, Nat.lt_succ_self b⟩)
          (by
            intro h; have hv := congrArg Fin.val h
            simp [incCarryWire, incDataWire] at hv)]
      ++ backwardUncompute (b + 1) b (Nat.lt_succ_self b)
      ++ [mkCnot (incCtrlWire (b + 1)) (incCarryWire (b + 1) 0)
          (by intro h; have hv := congrArg Fin.val h; simp [incCtrlWire, incCarryWire] at hv)]

/-- `ctrlIncCircuit b` uses exactly `3 * b` elementary gates (`main.tex:440`). -/
theorem ctrlIncCircuit_length (b : ℕ) : (ctrlIncCircuit b).length = 3 * b := by
  cases b with
  | zero => rfl
  | succ b =>
    simp only [ctrlIncCircuit, List.length_append, List.length_cons, List.length_nil,
      forwardCarries_length, backwardUncompute_length]
    omega

/-- Every gate in `ctrlIncCircuit b` is elementary (`CNOT` or `Toffoli`). -/
theorem ctrlIncCircuit_elementary (b : ℕ) :
    ∀ g ∈ ctrlIncCircuit b, IsElementaryGate g := by
  cases b with
  | zero => intro g hg; nomatch hg
  | succ b =>
    intro g hg
    simp only [ctrlIncCircuit, List.mem_append, List.mem_singleton] at hg
    rcases hg with (((rfl | h1) | rfl) | h2) | rfl
    · exact isElementaryGate_mkCnot ..
    · exact forwardCarries_elementary (b + 1) b (Nat.lt_succ_self b) g h1
    · exact isElementaryGate_mkCnot ..
    · exact backwardUncompute_elementary (b + 1) b (Nat.lt_succ_self b) g h2
    · exact isElementaryGate_mkCnot ..

/-- Exact basis-state semantics of `ctrlIncCircuit b`: increments `x` modulo `2^b` when `u = true`,
fixes `x` when `u = false`, and returns all `b` carry ancillas to `ancZero b`. -/
theorem ctrlIncCircuit_eval_ket (b : ℕ) (u : Bool) (x : Fin b → Bool) :
    Cslib.Quantum.Circuit.eval (ctrlIncCircuit b)
      (Cslib.Quantum.ket (packIncState b u x (ancZero b))) =
    Cslib.Quantum.ket (packIncState b u (if u then incPerm b x else x) (ancZero b)) := by
  cases b with
  | zero =>
    simp only [ctrlIncCircuit, Cslib.Quantum.Circuit.eval_nil]
    congr 2
    ext i; exact i.elim0
  | succ b =>
    simp only [ctrlIncCircuit, Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_cons,
      Cslib.Quantum.Circuit.eval_nil]
    rw [mkCnot_eval_ket, packIncState_ctrl, packIncState_carry, packIncState_update_carry]
    have hinit : Function.update (ancZero (b + 1)) 0 (ancZero (b + 1) 0 ^^ u) =
        (fun j : Fin (b + 1) ↦ if j.1 = 0 then u else false) := by
      ext j
      by_cases hj : j = 0
      · subst hj; rw [Function.update_self]; simp [ancZero_apply]
      · have hne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        rw [Function.update_of_ne hj]; simp [hne, ancZero_apply]
    rw [hinit, forwardCarries_eval (b + 1) u x b (Nat.lt_succ_self b)]
    rw [mkCnot_eval_ket, packIncState_carry, packIncState_data, packIncState_update_data]
    have hmsb : Function.update x ⟨b, Nat.lt_succ_self b⟩
        (x ⟨b, Nat.lt_succ_self b⟩ ^^ (if b ≤ b then carryBit u x b else false)) =
        (fun j : Fin (b + 1) ↦ if b ≤ j.1 then x j ^^ carryBit u x j.1 else x j) := by
      ext j
      by_cases hj : j = ⟨b, Nat.lt_succ_self b⟩
      · subst hj; rw [Function.update_self]; simp
      · have hlt : ¬ (b ≤ j.1) := by
          have : j.1 ≠ b := fun h ↦ hj (Fin.ext h)
          omega
        rw [Function.update_of_ne hj]; simp [hlt]
    rw [hmsb, backwardUncompute_eval (b + 1) u x b (Nat.lt_succ_self b)]
    rw [mkCnot_eval_ket, packIncState_ctrl, packIncState_carry, packIncState_update_carry]
    congr 2
    · ext j
      cases u
      · simp [carryBit]
      · simp [incPerm_eq_xor_carry]
    · ext j
      by_cases hj : j = 0
      · subst hj; rw [Function.update_self]; simp [ancZero_apply]
      · have hne : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        rw [Function.update_of_ne hj]; simp [hne, ancZero_apply]

/-- Explicit `3b`-gate elementary `{CNOT, Toffoli}` circuit implementing the controlled decrementer
`C(Q_{2^b}†)` by reversing `ctrlIncCircuit b`. -/
noncomputable def ctrlDecCircuit (b : ℕ) : Cslib.Quantum.Circuit (2 * b + 1) :=
  (ctrlIncCircuit b).reverse

/-- `ctrlDecCircuit b` uses `3 * b` elementary gates. -/
theorem ctrlDecCircuit_length (b : ℕ) : (ctrlDecCircuit b).length = 3 * b := by
  simp [ctrlDecCircuit, ctrlIncCircuit_length]

/-- Every gate in `ctrlDecCircuit b` is elementary. -/
theorem ctrlDecCircuit_elementary (b : ℕ) : ∀ g ∈ ctrlDecCircuit b, IsElementaryGate g :=
  isElementary_reverse _ (ctrlIncCircuit_elementary b)

/-- Exact basis-state semantics of `ctrlDecCircuit b`: decrements `x` modulo `2^b` when `u = true`,
fixes `x` when `u = false`, and restores all `b` carry ancillas to `ancZero b`. -/
theorem ctrlDecCircuit_eval_ket (b : ℕ) (u : Bool) (x : Fin b → Bool) :
    Cslib.Quantum.Circuit.eval (ctrlDecCircuit b)
      (Cslib.Quantum.ket (packIncState b u x (ancZero b))) =
    Cslib.Quantum.ket (packIncState b u (if u then (incPerm b).symm x else x) (ancZero b)) := by
  let x₀ : Fin b → Bool := if u then (incPerm b).symm x else x
  have hfwd := ctrlIncCircuit_eval_ket b u x₀
  have hx0 : (if u then incPerm b x₀ else x₀) = x := by
    cases u <;> simp [x₀]
  rw [hx0] at hfwd
  rw [← hfwd, ctrlDecCircuit]
  exact circuit_eval_reverse_eval (ctrlIncCircuit b) (ctrlIncCircuit_elementary b) _

end

end Papers.arxiv_2604_19688
