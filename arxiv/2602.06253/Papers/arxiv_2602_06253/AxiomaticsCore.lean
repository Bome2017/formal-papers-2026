module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Becker, Anupam Das, Sonia Marin,
   Paaras Padhiar, "The proof theory and semantics of second-order (intuitionistic) tense
   logic", arXiv:2602.06253 (v1), https://arxiv.org/abs/2602.06253. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06253.Syntax

/-!
# Core Axiomatisations of Second-Order Intuitionistic Tense Logic

Formalizes Section 2.2 of `arXiv:2602.06253v1`:
- the expanded language `FormulaDia` with primitive diamonds `◇`, `◆` and its axiomatisation
  `IKt2DiaProvable`, proving equivalence with impredicative encodings (`dia_iff_so_dfn`,
  `bdia_iff_so_dfn`);
- the minimal axiomatisation `IKt2CoreProvable` and full axiomatisation `IKt2Provable`,
  proving their equivalence via derivability of the four redundant diamond axioms
  (`ikt2Core_iff_ikt2`);
- closedness, `□`/`■` symmetry (`ikt2_swapBox`), and propositional-symbol renaming
  (`ikt2_renameProp`).
-/

namespace Papers.arxiv_2602_06253

public section

/-! ### Expanded Language with Primitive Diamonds -/

/-- Second-order tense formulas expanded with primitive forward and backward diamonds `◇`, `◆`. -/
inductive FormulaDia : Type
  | prop : ℕ → FormulaDia
  | bvar : ℕ → FormulaDia
  | imp : FormulaDia → FormulaDia → FormulaDia
  | box : FormulaDia → FormulaDia
  | bbox : FormulaDia → FormulaDia
  | dia : FormulaDia → FormulaDia
  | bdia : FormulaDia → FormulaDia
  | all : FormulaDia → FormulaDia
  deriving DecidableEq, Repr

namespace FormulaDia

/-- `ClosedAt k A` holds when every free de Bruijn variable index in `A` is below `k`. -/
@[expose] public def ClosedAt : ℕ → FormulaDia → Prop
  | _, prop _ => True
  | k, bvar i => i < k
  | k, imp A B => ClosedAt k A ∧ ClosedAt k B
  | k, box A => ClosedAt k A
  | k, bbox A => ClosedAt k A
  | k, dia A => ClosedAt k A
  | k, bdia A => ClosedAt k A
  | k, all A => ClosedAt (k + 1) A

/-- A `FormulaDia` is closed when it contains no free second-order variables. -/
abbrev IsClosed (A : FormulaDia) : Prop := ClosedAt 0 A

@[simp] theorem closedAt_prop (k P : ℕ) : ClosedAt k (prop P) ↔ True := Iff.rfl
@[simp] theorem closedAt_bvar (k i : ℕ) : ClosedAt k (bvar i) ↔ i < k := Iff.rfl
@[simp] theorem closedAt_imp (k : ℕ) (A B : FormulaDia) :
    ClosedAt k (imp A B) ↔ ClosedAt k A ∧ ClosedAt k B := Iff.rfl
@[simp] theorem closedAt_box (k : ℕ) (A : FormulaDia) : ClosedAt k (box A) ↔ ClosedAt k A := Iff.rfl
@[simp] theorem closedAt_bbox (k : ℕ) (A : FormulaDia) :
    ClosedAt k (bbox A) ↔ ClosedAt k A := Iff.rfl
@[simp] theorem closedAt_dia (k : ℕ) (A : FormulaDia) : ClosedAt k (dia A) ↔ ClosedAt k A := Iff.rfl
@[simp] theorem closedAt_bdia (k : ℕ) (A : FormulaDia) :
    ClosedAt k (bdia A) ↔ ClosedAt k A := Iff.rfl
@[simp] theorem closedAt_all (k : ℕ) (A : FormulaDia) :
    ClosedAt k (all A) ↔ ClosedAt (k + 1) A := Iff.rfl

private theorem closedAt_mono {k m : ℕ} {A : FormulaDia} (h : ClosedAt k A) (hkm : k ≤ m) :
    ClosedAt m A := by
  induction A generalizing k m with
  | prop _ => trivial
  | bvar i => exact Nat.lt_of_lt_of_le h hkm
  | imp A B ihA ihB => exact ⟨ihA h.1 hkm, ihB h.2 hkm⟩
  | box A ih | bbox A ih | dia A ih | bdia A ih => exact ih h hkm
  | all A ih => exact ih h (Nat.add_le_add_right hkm 1)

private theorem isClosed_imp {A B : FormulaDia} (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed (imp A B) := ⟨hA, hB⟩

/-- Shift de Bruijn indices `≥ c` up by `d` in a `FormulaDia`. -/
@[expose] public def shift (d c : ℕ) : FormulaDia → FormulaDia
  | prop P => prop P
  | bvar i => if c ≤ i then bvar (i + d) else bvar i
  | imp A B => imp (shift d c A) (shift d c B)
  | box A => box (shift d c A)
  | bbox A => bbox (shift d c A)
  | dia A => dia (shift d c A)
  | bdia A => bdia (shift d c A)
  | all A => all (shift d (c + 1) A)

@[simp] theorem shift_prop (d c P : ℕ) : shift d c (prop P) = prop P := rfl
@[simp] theorem shift_imp (d c : ℕ) (A B : FormulaDia) :
    shift d c (imp A B) = imp (shift d c A) (shift d c B) := rfl
@[simp] theorem shift_box (d c : ℕ) (A : FormulaDia) :
    shift d c (box A) = box (shift d c A) := rfl
@[simp] theorem shift_bbox (d c : ℕ) (A : FormulaDia) :
    shift d c (bbox A) = bbox (shift d c A) := rfl
@[simp] theorem shift_dia (d c : ℕ) (A : FormulaDia) :
    shift d c (dia A) = dia (shift d c A) := rfl
@[simp] theorem shift_bdia (d c : ℕ) (A : FormulaDia) :
    shift d c (bdia A) = bdia (shift d c A) := rfl
@[simp] theorem shift_all (d c : ℕ) (A : FormulaDia) :
    shift d c (all A) = all (shift d (c + 1) A) := rfl

private theorem closedAt_shift {d c k : ℕ} {A : FormulaDia} (h : ClosedAt k A) :
    ClosedAt (k + d) (shift d c A) := by
  induction A generalizing c k with
  | prop _ => trivial
  | bvar i =>
    dsimp [shift]
    split_ifs <;> simp only [closedAt_bvar] at h ⊢ <;> omega
  | imp A B ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | box A ih | bbox A ih | dia A ih | bdia A ih => exact ih h
  | all A ih =>
    have := ih (c := c + 1) (k := k + 1) h
    simpa [Nat.add_right_comm] using this

/-- Substitute `C` at de Bruijn level `k`, decrementing indices strictly above `k`. -/
@[expose] public def substAt (k : ℕ) (C : FormulaDia) : FormulaDia → FormulaDia
  | prop P => prop P
  | bvar i => if i = k then C else if k < i then bvar (i - 1) else bvar i
  | imp A B => imp (substAt k C A) (substAt k C B)
  | box A => box (substAt k C A)
  | bbox A => bbox (substAt k C A)
  | dia A => dia (substAt k C A)
  | bdia A => bdia (substAt k C A)
  | all A => all (substAt (k + 1) (shift 1 0 C) A)

/-- Capture-avoiding substitution of `C` for de Bruijn index `0` in a `FormulaDia`. -/
@[expose] public def subst0 (A C : FormulaDia) : FormulaDia := substAt 0 C A

@[simp] theorem subst0_prop (P : ℕ) (C : FormulaDia) : subst0 (prop P) C = prop P := rfl
@[simp] theorem subst0_bvar_zero (C : FormulaDia) : subst0 (bvar 0) C = C := rfl
@[simp] theorem subst0_imp (A B C : FormulaDia) :
    subst0 (imp A B) C = imp (subst0 A C) (subst0 B C) := rfl
@[simp] theorem subst0_box (A C : FormulaDia) : subst0 (box A) C = box (subst0 A C) := rfl
@[simp] theorem subst0_bbox (A C : FormulaDia) : subst0 (bbox A) C = bbox (subst0 A C) := rfl
@[simp] theorem subst0_dia (A C : FormulaDia) : subst0 (dia A) C = dia (subst0 A C) := rfl
@[simp] theorem subst0_bdia (A C : FormulaDia) : subst0 (bdia A) C = bdia (subst0 A C) := rfl

private theorem substAt_shift1 (k : ℕ) (C A : FormulaDia) :
    substAt k C (shift 1 k A) = A := by
  induction A generalizing k C with
  | prop _ => rfl
  | bvar i =>
    by_cases h : k ≤ i
    · have h1 : i + 1 ≠ k := by omega
      have h2 : k < i + 1 := by omega
      simp [shift, substAt, h, h1, h2]
    · have h1 : i ≠ k := by omega
      have h2 : ¬ k < i := by omega
      simp [shift, substAt, h, h1, h2]
  | imp A B ihA ihB => simp [substAt, ihA, ihB]
  | box A ih | bbox A ih | dia A ih | bdia A ih => simp [substAt, ih]
  | all A ih => simp [substAt, ih]

theorem subst0_shift1 (A C : FormulaDia) : subst0 (shift 1 0 A) C = A :=
  substAt_shift1 0 C A

private theorem substAt_closedAt {k : ℕ} {A : FormulaDia} (hA : ClosedAt k A) (C : FormulaDia) :
    substAt k C A = A := by
  induction A generalizing k C with
  | prop _ => rfl
  | bvar i =>
    have hi : i < k := hA
    simp [substAt, Nat.ne_of_lt hi, Nat.not_lt_of_gt hi]
  | imp A B ihA ihB => simp [substAt, ihA hA.1, ihB hA.2]
  | box A ih | bbox A ih | dia A ih | bdia A ih => simp [substAt, ih hA]
  | all A ih => simp [substAt, ih hA]

theorem subst0_closed {A : FormulaDia} (hA : IsClosed A) (C : FormulaDia) :
    subst0 A C = A :=
  substAt_closedAt hA C

private theorem closedAt_substAt {k : ℕ} {A C : FormulaDia}
    (hA : ClosedAt (k + 1) A) (hC : ClosedAt k C) : ClosedAt k (substAt k C A) := by
  induction A generalizing k C with
  | prop _ => trivial
  | bvar i =>
    simp only [closedAt_bvar] at hA
    dsimp [substAt]
    split_ifs with h1 h2
    · exact hC
    · exact absurd hA (by omega)
    · simp only [closedAt_bvar]; omega
  | imp A B ihA ihB => exact ⟨ihA hA.1 hC, ihB hA.2 hC⟩
  | box A ih | bbox A ih | dia A ih | bdia A ih => exact ih hA hC
  | all A ih => exact ih hA (closedAt_shift hC)

theorem isClosed_subst0 {A C : FormulaDia} (hA : ClosedAt 1 A) (hC : IsClosed C) :
    IsClosed (subst0 A C) :=
  closedAt_substAt hA hC

/-- Finite set of propositional symbols occurring in a `FormulaDia`. -/
@[expose] public def propSyms : FormulaDia → Finset ℕ
  | prop P => {P}
  | bvar _ => ∅
  | imp A B => A.propSyms ∪ B.propSyms
  | box A => A.propSyms
  | bbox A => A.propSyms
  | dia A => A.propSyms
  | bdia A => A.propSyms
  | all A => A.propSyms

@[simp] theorem propSyms_prop (P : ℕ) : (prop P).propSyms = {P} := rfl
@[simp] theorem propSyms_bvar (i : ℕ) : (bvar i).propSyms = ∅ := rfl
@[simp] theorem propSyms_imp (A B : FormulaDia) :
    (imp A B).propSyms = A.propSyms ∪ B.propSyms := rfl
@[simp] theorem propSyms_box (A : FormulaDia) : (box A).propSyms = A.propSyms := rfl
@[simp] theorem propSyms_bbox (A : FormulaDia) : (bbox A).propSyms = A.propSyms := rfl
@[simp] theorem propSyms_dia (A : FormulaDia) : (dia A).propSyms = A.propSyms := rfl
@[simp] theorem propSyms_bdia (A : FormulaDia) : (bdia A).propSyms = A.propSyms := rfl
@[simp] theorem propSyms_all (A : FormulaDia) : (all A).propSyms = A.propSyms := rfl

@[simp] theorem propSyms_shift (d c : ℕ) (A : FormulaDia) :
    (shift d c A).propSyms = A.propSyms := by
  induction A generalizing c with
  | prop _ => rfl
  | bvar i => by_cases h : c ≤ i <;> simp [shift, h]
  | imp A B ihA ihB => simp [ihA, ihB]
  | box A ih | bbox A ih | dia A ih | bdia A ih | all A ih => simp [ih]

/-- Impredicative conjunction `A ∧ B` on `FormulaDia`. -/
@[expose] public def and (A B : FormulaDia) : FormulaDia :=
  all (imp (imp (shift 1 0 A) (imp (shift 1 0 B) (bvar 0))) (bvar 0))

/-- Bi-implication `A ↔ B` on `FormulaDia`. -/
@[expose] public def iff (A B : FormulaDia) : FormulaDia :=
  and (imp A B) (imp B A)

/-- Symmetry involution exchanging white (`□`, `◇`) and black (`■`, `◆`) modalities. -/
@[expose] public def swapBox : FormulaDia → FormulaDia
  | prop P => prop P
  | bvar i => bvar i
  | imp A B => imp (swapBox A) (swapBox B)
  | box A => bbox (swapBox A)
  | bbox A => box (swapBox A)
  | dia A => bdia (swapBox A)
  | bdia A => dia (swapBox A)
  | all A => all (swapBox A)

@[simp] theorem swapBox_prop (P : ℕ) : swapBox (prop P) = prop P := rfl
@[simp] theorem swapBox_bvar (i : ℕ) : swapBox (bvar i) = bvar i := rfl
@[simp] theorem swapBox_imp (A B : FormulaDia) :
    swapBox (imp A B) = imp (swapBox A) (swapBox B) := rfl
@[simp] theorem swapBox_box (A : FormulaDia) : swapBox (box A) = bbox (swapBox A) := rfl
@[simp] theorem swapBox_bbox (A : FormulaDia) : swapBox (bbox A) = box (swapBox A) := rfl
@[simp] theorem swapBox_dia (A : FormulaDia) : swapBox (dia A) = bdia (swapBox A) := rfl
@[simp] theorem swapBox_bdia (A : FormulaDia) : swapBox (bdia A) = dia (swapBox A) := rfl
@[simp] theorem swapBox_all (A : FormulaDia) : swapBox (all A) = all (swapBox A) := rfl

@[simp] theorem swapBox_involutive (A : FormulaDia) : swapBox (swapBox A) = A := by
  induction A with
  | prop _ | bvar _ => rfl
  | imp _ _ ihA ihB => simp [ihA, ihB]
  | box _ ih | bbox _ ih | dia _ ih | bdia _ ih | all _ ih => simp [ih]

private theorem swapBox_shift (d c : ℕ) (A : FormulaDia) :
    swapBox (shift d c A) = shift d c (swapBox A) := by
  induction A generalizing c with
  | prop _ => rfl
  | bvar i => by_cases h : c ≤ i <;> simp [shift, h]
  | imp _ _ ihA ihB => simp [ihA, ihB]
  | box _ ih | bbox _ ih | dia _ ih | bdia _ ih | all _ ih => simp [ih]

private theorem swapBox_substAt (k : ℕ) (C A : FormulaDia) :
    swapBox (substAt k C A) = substAt k (swapBox C) (swapBox A) := by
  induction A generalizing k C with
  | prop _ => rfl
  | bvar i => by_cases h1 : i = k <;> by_cases h2 : k < i <;> simp [substAt, h1, h2]
  | imp _ _ ihA ihB => simp [substAt, ihA, ihB]
  | box _ ih | bbox _ ih | dia _ ih | bdia _ ih => simp [substAt, ih]
  | all _ ih => simp [substAt, swapBox_shift, ih]

private theorem swapBox_subst0 (A C : FormulaDia) :
    swapBox (subst0 A C) = subst0 (swapBox A) (swapBox C) :=
  swapBox_substAt 0 C A

private theorem closedAt_swapBox {k : ℕ} {A : FormulaDia} (h : ClosedAt k A) :
    ClosedAt k (swapBox A) := by
  induction A generalizing k with
  | prop _ => trivial
  | bvar _ => exact h
  | imp _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | box _ ih | bbox _ ih | dia _ ih | bdia _ ih | all _ ih => exact ih h

@[simp] theorem propSyms_swapBox (A : FormulaDia) : (swapBox A).propSyms = A.propSyms := by
  induction A with
  | prop _ | bvar _ => rfl
  | imp _ _ ihA ihB => simp [ihA, ihB]
  | box _ ih | bbox _ ih | dia _ ih | bdia _ ih | all _ ih => exact ih

@[simp] theorem swapBox_and (A B : FormulaDia) :
    swapBox (and A B) = and (swapBox A) (swapBox B) := by
  simp [and, swapBox_shift]

@[simp] theorem swapBox_iff (A B : FormulaDia) :
    swapBox (iff A B) = iff (swapBox A) (swapBox B) := by
  simp [iff]

end FormulaDia

/-! ### Axiomatisation with Primitive Diamonds (`IKt2DiaProvable`) -/

/-- Axiomatic provability in second-order intuitionistic tense logic with primitive diamonds. -/
inductive IKt2DiaProvable : FormulaDia → Prop
  | axK {A B : FormulaDia} : A.IsClosed → B.IsClosed → IKt2DiaProvable (A.imp (B.imp A))
  | axS {A B C : FormulaDia} : A.IsClosed → B.IsClosed → C.IsClosed →
      IKt2DiaProvable ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axFunAll {A B : FormulaDia} : FormulaDia.ClosedAt 1 A → FormulaDia.ClosedAt 1 B →
      IKt2DiaProvable ((A.imp B).all.imp (A.all.imp B.all))
  | axVac {A : FormulaDia} : A.IsClosed → IKt2DiaProvable (A.imp A.all)
  | axCA {A C : FormulaDia} : FormulaDia.ClosedAt 1 A → C.IsClosed →
      IKt2DiaProvable (A.all.imp (A.subst0 C))
  | mp {A B : FormulaDia} : IKt2DiaProvable (A.imp B) → IKt2DiaProvable A → IKt2DiaProvable B
  | gen {A : FormulaDia} (P : ℕ) : FormulaDia.ClosedAt 1 A → P ∉ A.propSyms →
      IKt2DiaProvable (A.subst0 (FormulaDia.prop P)) → IKt2DiaProvable A.all
  | axDBox {A B : FormulaDia} : A.IsClosed → B.IsClosed →
      IKt2DiaProvable ((A.imp B).box.imp (A.box.imp B.box))
  | axDDia {A B : FormulaDia} : A.IsClosed → B.IsClosed →
      IKt2DiaProvable ((A.imp B).box.imp (A.dia.imp B.dia))
  | axDBBox {A B : FormulaDia} : A.IsClosed → B.IsClosed →
      IKt2DiaProvable ((A.imp B).bbox.imp (A.bbox.imp B.bbox))
  | axDBDia {A B : FormulaDia} : A.IsClosed → B.IsClosed →
      IKt2DiaProvable ((A.imp B).bbox.imp (A.bdia.imp B.bdia))
  | necBox {A : FormulaDia} : IKt2DiaProvable A → IKt2DiaProvable A.box
  | necBBox {A : FormulaDia} : IKt2DiaProvable A → IKt2DiaProvable A.bbox
  | axAdjBdiaBox {A : FormulaDia} : A.IsClosed → IKt2DiaProvable (A.box.bdia.imp A)
  | axAdjBoxBdia {A : FormulaDia} : A.IsClosed → IKt2DiaProvable (A.imp A.bdia.box)
  | axAdjDiaBBox {A : FormulaDia} : A.IsClosed → IKt2DiaProvable (A.bbox.dia.imp A)
  | axAdjBBoxDia {A : FormulaDia} : A.IsClosed → IKt2DiaProvable (A.imp A.dia.bbox)

private theorem dia_isClosed {A : FormulaDia} (h : IKt2DiaProvable A) : A.IsClosed := by
  induction h with
  | axK hA hB => exact ⟨hA, ⟨hB, hA⟩⟩
  | axS hA hB hC => exact ⟨⟨hA, ⟨hB, hC⟩⟩, ⟨⟨hA, hB⟩, ⟨hA, hC⟩⟩⟩
  | axFunAll hA hB => exact ⟨⟨hA, hB⟩, ⟨hA, hB⟩⟩
  | @axVac A₀ hA =>
    exact ⟨hA, FormulaDia.closedAt_mono (k := 0) (m := 1) hA (Nat.zero_le 1)⟩
  | axCA hA hC => exact ⟨hA, FormulaDia.isClosed_subst0 hA hC⟩
  | mp _ _ ih1 _ => exact ih1.2
  | gen _ hA _ _ _ => exact hA
  | axDBox hA hB | axDDia hA hB | axDBBox hA hB | axDBDia hA hB => exact ⟨⟨hA, hB⟩, ⟨hA, hB⟩⟩
  | necBox _ ih | necBBox _ ih => exact ih
  | axAdjBdiaBox hA | axAdjBoxBdia hA | axAdjDiaBBox hA | axAdjBBoxDia hA => exact ⟨hA, hA⟩

private theorem dia_swapBox {A : FormulaDia} (h : IKt2DiaProvable A) :
    IKt2DiaProvable A.swapBox := by
  induction h with
  | axK hA hB => exact .axK (FormulaDia.closedAt_swapBox hA) (FormulaDia.closedAt_swapBox hB)
  | axS hA hB hC =>
    exact .axS (FormulaDia.closedAt_swapBox hA) (FormulaDia.closedAt_swapBox hB)
      (FormulaDia.closedAt_swapBox hC)
  | axFunAll hA hB =>
    exact .axFunAll (FormulaDia.closedAt_swapBox hA) (FormulaDia.closedAt_swapBox hB)
  | axVac hA => exact .axVac (FormulaDia.closedAt_swapBox hA)
  | axCA hA hC =>
    rw [FormulaDia.swapBox_imp, FormulaDia.swapBox_all, FormulaDia.swapBox_subst0]
    exact .axCA (FormulaDia.closedAt_swapBox hA) (FormulaDia.closedAt_swapBox hC)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen P hA hP _ ih =>
    rw [FormulaDia.swapBox_all]
    refine .gen P (FormulaDia.closedAt_swapBox hA) (by simpa using hP) ?_
    simpa [FormulaDia.swapBox_subst0] using ih
  | axDBox hA hB =>
    exact .axDBBox (FormulaDia.closedAt_swapBox hA) (FormulaDia.closedAt_swapBox hB)
  | axDDia hA hB =>
    exact .axDBDia (FormulaDia.closedAt_swapBox hA) (FormulaDia.closedAt_swapBox hB)
  | axDBBox hA hB =>
    exact .axDBox (FormulaDia.closedAt_swapBox hA) (FormulaDia.closedAt_swapBox hB)
  | axDBDia hA hB =>
    exact .axDDia (FormulaDia.closedAt_swapBox hA) (FormulaDia.closedAt_swapBox hB)
  | necBox _ ih => exact .necBBox ih
  | necBBox _ ih => exact .necBox ih
  | axAdjBdiaBox hA => exact .axAdjDiaBBox (FormulaDia.closedAt_swapBox hA)
  | axAdjBoxBdia hA => exact .axAdjBBoxDia (FormulaDia.closedAt_swapBox hA)
  | axAdjDiaBBox hA => exact .axAdjBdiaBox (FormulaDia.closedAt_swapBox hA)
  | axAdjBBoxDia hA => exact .axAdjBoxBdia (FormulaDia.closedAt_swapBox hA)

private theorem dia_imp_refl {A : FormulaDia} (hA : A.IsClosed) :
    IKt2DiaProvable (A.imp A) :=
  .mp (.mp (.axS (B := A.imp A) hA (FormulaDia.isClosed_imp hA hA) hA)
    (.axK hA (FormulaDia.isClosed_imp hA hA))) (.axK hA hA)

private theorem dia_imp_right {A B C : FormulaDia} (hA : A.IsClosed)
    (h : IKt2DiaProvable (B.imp C)) : IKt2DiaProvable ((A.imp B).imp (A.imp C)) :=
  have ⟨hB, hC⟩ := dia_isClosed h
  .mp (.axS hA hB hC) (.mp (.axK (FormulaDia.isClosed_imp hB hC) hA) h)

private theorem dia_imp_trans {A B C : FormulaDia}
    (h1 : IKt2DiaProvable (A.imp B)) (h2 : IKt2DiaProvable (B.imp C)) :
    IKt2DiaProvable (A.imp C) :=
  .mp (dia_imp_right (dia_isClosed h1).1 h2) h1

private theorem dia_imp_swap {A B C : FormulaDia}
    (h : IKt2DiaProvable (A.imp (B.imp C))) : IKt2DiaProvable (B.imp (A.imp C)) :=
  have ⟨hA, hB, hC⟩ := dia_isClosed h
  dia_imp_trans (.axK hB hA) (.mp (.axS hA hB hC) h)

private theorem dia_imp_comp {A B C : FormulaDia}
    (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed) :
    IKt2DiaProvable ((B.imp C).imp ((A.imp B).imp (A.imp C))) :=
  dia_imp_trans (.axK (FormulaDia.isClosed_imp hB hC) hA) (.axS hA hB hC)

private theorem dia_gen_imp {A B : FormulaDia} (P : ℕ) (hA : A.IsClosed)
    (hB : FormulaDia.ClosedAt 1 B) (hPA : P ∉ A.propSyms) (hPB : P ∉ B.propSyms)
    (h : IKt2DiaProvable (A.imp (B.subst0 (FormulaDia.prop P)))) :
    IKt2DiaProvable (A.imp B.all) := by
  have hsubst : (A.imp B).subst0 (FormulaDia.prop P) =
      A.imp (B.subst0 (FormulaDia.prop P)) := by
    simp [FormulaDia.subst0_closed hA]
  have hgen : IKt2DiaProvable (A.imp B).all :=
    .gen P ⟨FormulaDia.closedAt_mono hA (Nat.zero_le 1), hB⟩ (by simp [hPA, hPB]) (hsubst ▸ h)
  have hfun := IKt2DiaProvable.mp (.axFunAll (FormulaDia.closedAt_mono hA (Nat.zero_le 1)) hB) hgen
  exact dia_imp_trans (.axVac hA) hfun

private theorem dia_and_intro {A B : FormulaDia} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2DiaProvable (A.imp (B.imp (A.and B))) := by
  let P := Formula.freshNat (A.propSyms ∪ B.propSyms)
  have hPA : P ∉ A.propSyms := fun hm => Formula.freshNat_not_mem _ (Finset.mem_union_left _ hm)
  have hPB : P ∉ B.propSyms := fun hm => Formula.freshNat_not_mem _ (Finset.mem_union_right _ hm)
  have hP : (FormulaDia.prop P).IsClosed := trivial
  have hBP : (B.imp (.prop P)).IsClosed := FormulaDia.isClosed_imp hB hP
  have hABP : (A.imp (B.imp (.prop P))).IsClosed := FormulaDia.isClosed_imp hA hBP
  have heval1 : IKt2DiaProvable (A.imp ((A.imp (B.imp (.prop P))).imp (B.imp (.prop P)))) :=
    dia_imp_swap (dia_imp_refl hABP)
  have heval2 : IKt2DiaProvable (B.imp ((B.imp (.prop P)).imp (.prop P))) :=
    dia_imp_swap (dia_imp_refl hBP)
  have hcomp := dia_imp_swap (dia_imp_comp hABP hBP hP)
  have hstep1 := dia_imp_swap (dia_imp_trans heval1 hcomp)
  have hstep2 := dia_imp_swap (dia_imp_trans heval2 hstep1)
  let body := FormulaDia.imp (FormulaDia.imp (A.shift 1 0)
    (FormulaDia.imp (B.shift 1 0) (FormulaDia.bvar 0))) (FormulaDia.bvar 0)
  have hbody : FormulaDia.ClosedAt 1 body :=
    ⟨⟨FormulaDia.closedAt_shift (d := 1) (c := 0) hA,
      ⟨FormulaDia.closedAt_shift (d := 1) (c := 0) hB, Nat.zero_lt_succ 0⟩⟩,
      Nat.zero_lt_succ 0⟩
  have hsubst : (B.imp body).subst0 (.prop P) =
      .imp B (.imp (.imp A (.imp B (.prop P))) (.prop P)) := by
    simp [body, FormulaDia.subst0_closed hB, FormulaDia.subst0_shift1]
  have hgen : IKt2DiaProvable (A.imp (B.imp body).all) :=
    dia_gen_imp P hA ⟨FormulaDia.closedAt_mono (k := 0) (m := 1) hB (Nat.zero_le 1), hbody⟩
      hPA (by simp [body, hPA, hPB]) (hsubst ▸ hstep2)
  have hlift : IKt2DiaProvable ((B.imp body).all.imp (B.imp (A.and B))) :=
    dia_imp_swap (dia_imp_trans (.axVac hB)
      (dia_imp_swap (.axFunAll (FormulaDia.closedAt_mono (k := 0) (m := 1) hB (Nat.zero_le 1))
        hbody)))
  exact dia_imp_trans hgen hlift

/-- Theorem `dia-iff-so-dfn` (part 1): equivalence between primitive `◇A` and its
second-order impredicative encoding. -/
theorem dia_iff_so_dfn {A : FormulaDia} (hA : A.IsClosed) :
    IKt2DiaProvable (FormulaDia.iff A.dia
      (FormulaDia.all (FormulaDia.imp (FormulaDia.box
        (FormulaDia.imp (A.shift 1 0) (FormulaDia.bbox (FormulaDia.bvar 0))))
        (FormulaDia.bvar 0)))) := by
  let body := FormulaDia.imp (FormulaDia.box
    (FormulaDia.imp (A.shift 1 0) (FormulaDia.bbox (FormulaDia.bvar 0)))) (FormulaDia.bvar 0)
  have hbody : FormulaDia.ClosedAt 1 body :=
    ⟨⟨FormulaDia.closedAt_shift (d := 1) (c := 0) hA, Nat.zero_lt_succ 0⟩, Nat.zero_lt_succ 0⟩
  let P := Formula.freshNat A.propSyms
  have hPA : P ∉ A.propSyms := Formula.freshNat_not_mem _
  have hP : (FormulaDia.prop P).IsClosed := trivial
  have hadj : IKt2DiaProvable ((FormulaDia.prop P).bbox.dia.imp (.prop P)) :=
    .axAdjDiaBBox hP
  have hdd : IKt2DiaProvable ((A.imp (FormulaDia.prop P).bbox).box.imp
      (A.dia.imp (FormulaDia.prop P).bbox.dia)) := .axDDia hA hP
  have hfwd0 : IKt2DiaProvable
      (A.dia.imp ((A.imp (FormulaDia.prop P).bbox).box.imp (.prop P))) :=
    dia_imp_swap (dia_imp_trans hdd (dia_imp_right hA hadj))
  have hsubstP : body.subst0 (.prop P) = .imp (.box (.imp A (.bbox (.prop P)))) (.prop P) := by
    simp [body, FormulaDia.subst0_shift1]
  have hfwd : IKt2DiaProvable (A.dia.imp body.all) :=
    dia_gen_imp P hA hbody hPA (by simp [body, hPA]) (hsubstP ▸ hfwd0)
  have hnec : IKt2DiaProvable (A.imp A.dia.bbox).box :=
    .necBox (.axAdjBBoxDia hA)
  have heval : IKt2DiaProvable (((A.imp A.dia.bbox).box.imp A.dia).imp A.dia) :=
    .mp (dia_imp_swap (dia_imp_refl
      (FormulaDia.isClosed_imp (FormulaDia.isClosed_imp hA hA) hA))) hnec
  have hca : IKt2DiaProvable (body.all.imp (body.subst0 A.dia)) :=
    .axCA hbody hA
  have hsubstDia : body.subst0 A.dia = .imp (.box (.imp A (.bbox A.dia))) A.dia := by
    simp [body, FormulaDia.subst0_shift1]
  have hbwd : IKt2DiaProvable (body.all.imp A.dia) :=
    dia_imp_trans (hsubstDia ▸ hca) heval
  exact .mp (.mp (dia_and_intro (FormulaDia.isClosed_imp hA hbody)
    (FormulaDia.isClosed_imp hbody hA)) hfwd) hbwd

/-- Theorem `dia-iff-so-dfn` (part 2): equivalence between primitive `◆A` and its
second-order impredicative encoding. -/
theorem bdia_iff_so_dfn {A : FormulaDia} (hA : A.IsClosed) :
    IKt2DiaProvable (FormulaDia.iff A.bdia
      (FormulaDia.all (FormulaDia.imp (FormulaDia.bbox
        (FormulaDia.imp (A.shift 1 0) (FormulaDia.box (FormulaDia.bvar 0))))
        (FormulaDia.bvar 0)))) := by
  have h := dia_swapBox (dia_iff_so_dfn (FormulaDia.closedAt_swapBox hA))
  simpa [FormulaDia.swapBox_shift] using h

/-! ### Minimal and Full Axiomatisations of `IKt2` -/

/-- Minimal axiomatic provability in `IKt2` without the four redundant diamond axioms. -/
inductive IKt2CoreProvable : Formula → Prop
  | axK {A B : Formula} : A.IsClosed → B.IsClosed → IKt2CoreProvable (A.imp (B.imp A))
  | axS {A B C : Formula} : A.IsClosed → B.IsClosed → C.IsClosed →
      IKt2CoreProvable ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axFunAll {A B : Formula} : Formula.ClosedAt 1 A → Formula.ClosedAt 1 B →
      IKt2CoreProvable ((A.imp B).all.imp (A.all.imp B.all))
  | axVac {A : Formula} : A.IsClosed → IKt2CoreProvable (A.imp A.all)
  | axCA {A C : Formula} : Formula.ClosedAt 1 A → C.IsClosed →
      IKt2CoreProvable (A.all.imp (A.subst0 C))
  | mp {A B : Formula} : IKt2CoreProvable (A.imp B) → IKt2CoreProvable A → IKt2CoreProvable B
  | gen {A : Formula} (P : ℕ) : Formula.ClosedAt 1 A → P ∉ A.propSyms →
      IKt2CoreProvable (A.subst0 (Formula.prop P)) → IKt2CoreProvable A.all
  | axDBox {A B : Formula} : A.IsClosed → B.IsClosed →
      IKt2CoreProvable ((A.imp B).box.imp (A.box.imp B.box))
  | axDBBox {A B : Formula} : A.IsClosed → B.IsClosed →
      IKt2CoreProvable ((A.imp B).bbox.imp (A.bbox.imp B.bbox))
  | necBox {A : Formula} : IKt2CoreProvable A → IKt2CoreProvable A.box
  | necBBox {A : Formula} : IKt2CoreProvable A → IKt2CoreProvable A.bbox
  | axAdjBoxBdia {A : Formula} : A.IsClosed → IKt2CoreProvable (A.imp A.bdia.box)
  | axAdjBBoxDia {A : Formula} : A.IsClosed → IKt2CoreProvable (A.imp A.dia.bbox)

/-- Full axiomatic provability in second-order intuitionistic tense logic `IKt2`. -/
inductive IKt2Provable : Formula → Prop
  | axK {A B : Formula} : A.IsClosed → B.IsClosed → IKt2Provable (A.imp (B.imp A))
  | axS {A B C : Formula} : A.IsClosed → B.IsClosed → C.IsClosed →
      IKt2Provable ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axFunAll {A B : Formula} : Formula.ClosedAt 1 A → Formula.ClosedAt 1 B →
      IKt2Provable ((A.imp B).all.imp (A.all.imp B.all))
  | axVac {A : Formula} : A.IsClosed → IKt2Provable (A.imp A.all)
  | axCA {A C : Formula} : Formula.ClosedAt 1 A → C.IsClosed →
      IKt2Provable (A.all.imp (A.subst0 C))
  | mp {A B : Formula} : IKt2Provable (A.imp B) → IKt2Provable A → IKt2Provable B
  | gen {A : Formula} (P : ℕ) : Formula.ClosedAt 1 A → P ∉ A.propSyms →
      IKt2Provable (A.subst0 (Formula.prop P)) → IKt2Provable A.all
  | axDBox {A B : Formula} : A.IsClosed → B.IsClosed →
      IKt2Provable ((A.imp B).box.imp (A.box.imp B.box))
  | axDDia {A B : Formula} : A.IsClosed → B.IsClosed →
      IKt2Provable ((A.imp B).box.imp (A.dia.imp B.dia))
  | axDBBox {A B : Formula} : A.IsClosed → B.IsClosed →
      IKt2Provable ((A.imp B).bbox.imp (A.bbox.imp B.bbox))
  | axDBDia {A B : Formula} : A.IsClosed → B.IsClosed →
      IKt2Provable ((A.imp B).bbox.imp (A.bdia.imp B.bdia))
  | necBox {A : Formula} : IKt2Provable A → IKt2Provable A.box
  | necBBox {A : Formula} : IKt2Provable A → IKt2Provable A.bbox
  | axAdjBdiaBox {A : Formula} : A.IsClosed → IKt2Provable (A.box.bdia.imp A)
  | axAdjBoxBdia {A : Formula} : A.IsClosed → IKt2Provable (A.imp A.bdia.box)
  | axAdjDiaBBox {A : Formula} : A.IsClosed → IKt2Provable (A.bbox.dia.imp A)
  | axAdjBBoxDia {A : Formula} : A.IsClosed → IKt2Provable (A.imp A.dia.bbox)

/-- Every formula provable in `IKt2` is closed. -/
theorem ikt2_isClosed {A : Formula} (h : IKt2Provable A) : A.IsClosed := by
  induction h with
  | axK hA hB => exact ⟨hA, ⟨hB, hA⟩⟩
  | axS hA hB hC => exact ⟨⟨hA, ⟨hB, hC⟩⟩, ⟨⟨hA, hB⟩, ⟨hA, hC⟩⟩⟩
  | axFunAll hA hB => exact ⟨⟨hA, hB⟩, ⟨hA, hB⟩⟩
  | axVac hA => exact Formula.isClosed_imp hA (hA.mono (Nat.zero_le 1))
  | axCA hA hC => exact ⟨hA, Formula.isClosed_subst0 hA hC⟩
  | mp _ _ ih1 _ => exact ih1.2
  | gen _ hA _ _ _ => exact hA
  | axDBox hA hB | axDBBox hA hB => exact ⟨⟨hA, hB⟩, ⟨hA, hB⟩⟩
  | axDDia hA hB => exact ⟨⟨hA, hB⟩, ⟨Formula.isClosed_dia hA, Formula.isClosed_dia hB⟩⟩
  | axDBDia hA hB => exact ⟨⟨hA, hB⟩, ⟨Formula.isClosed_bdia hA, Formula.isClosed_bdia hB⟩⟩
  | necBox _ ih | necBBox _ ih => exact ih
  | axAdjBdiaBox hA => exact ⟨Formula.isClosed_bdia hA, hA⟩
  | axAdjBoxBdia hA => exact ⟨hA, Formula.isClosed_bdia hA⟩
  | axAdjDiaBBox hA => exact ⟨Formula.isClosed_dia hA, hA⟩
  | axAdjBBoxDia hA => exact ⟨hA, Formula.isClosed_dia hA⟩

/-- Symmetry of `IKt2`: swapping `□` and `■` preserves provability. -/
theorem ikt2_swapBox {A : Formula} (h : IKt2Provable A) : IKt2Provable A.swapBox := by
  induction h with
  | axK hA hB => exact .axK (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hB)
  | axS hA hB hC =>
    exact .axS (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hB)
      (Formula.closedAt_swapBox hC)
  | axFunAll hA hB =>
    exact .axFunAll (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hB)
  | axVac hA => exact .axVac (Formula.closedAt_swapBox hA)
  | axCA hA hC =>
    rw [Formula.swapBox_imp, Formula.swapBox_all, Formula.swapBox_subst0]
    exact .axCA (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hC)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen P hA hP _ ih =>
    rw [Formula.swapBox_all]
    refine .gen P (Formula.closedAt_swapBox hA) (by simpa using hP) ?_
    simpa [Formula.swapBox_subst0] using ih
  | axDBox hA hB => exact .axDBBox (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hB)
  | axDDia hA hB =>
    simpa using IKt2Provable.axDBDia (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hB)
  | axDBBox hA hB => exact .axDBox (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hB)
  | axDBDia hA hB =>
    simpa using IKt2Provable.axDDia (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hB)
  | necBox _ ih => exact .necBBox ih
  | necBBox _ ih => exact .necBox ih
  | axAdjBdiaBox hA =>
    simpa using IKt2Provable.axAdjDiaBBox (Formula.closedAt_swapBox hA)
  | axAdjBoxBdia hA =>
    simpa using IKt2Provable.axAdjBBoxDia (Formula.closedAt_swapBox hA)
  | axAdjDiaBBox hA =>
    simpa using IKt2Provable.axAdjBdiaBox (Formula.closedAt_swapBox hA)
  | axAdjBBoxDia hA =>
    simpa using IKt2Provable.axAdjBoxBdia (Formula.closedAt_swapBox hA)

/-- Renaming propositional symbols preserves `IKt2` provability. -/
theorem ikt2_renameProp (f : ℕ → ℕ) {A : Formula} (h : IKt2Provable A) :
    IKt2Provable (A.renameProp f) := by
  induction h generalizing f with
  | axK hA hB => exact .axK (Formula.closedAt_renameProp f hA) (Formula.closedAt_renameProp f hB)
  | axS hA hB hC =>
    exact .axS (Formula.closedAt_renameProp f hA) (Formula.closedAt_renameProp f hB)
      (Formula.closedAt_renameProp f hC)
  | axFunAll hA hB =>
    exact .axFunAll (Formula.closedAt_renameProp f hA) (Formula.closedAt_renameProp f hB)
  | axVac hA => exact .axVac (Formula.closedAt_renameProp f hA)
  | axCA hA hC =>
    rw [Formula.renameProp_imp, Formula.renameProp_all, Formula.renameProp_subst0]
    exact .axCA (Formula.closedAt_renameProp f hA) (Formula.closedAt_renameProp f hC)
  | mp _ _ ih1 ih2 => exact .mp (ih1 f) (ih2 f)
  | @gen A₀ P hA₀ hP _ ih =>
    let Q := Formula.freshNat (A₀.renameProp f).propSyms
    have hQ : Q ∉ (A₀.renameProp f).propSyms := Formula.freshNat_not_mem _
    let g : ℕ → ℕ := fun R => if R = P then Q else f R
    have hcongr : A₀.renameProp g = A₀.renameProp f := by
      apply Formula.renameProp_congr
      intro R hR
      have hne : R ≠ P := fun heq => hP (heq ▸ hR)
      simp [g, hne]
    have hren : (A₀.subst0 (Formula.prop P)).renameProp g =
        (A₀.renameProp f).subst0 (Formula.prop Q) := by
      rw [Formula.renameProp_subst0, hcongr]
      simp [g]
    have hsub' := ih g
    rw [hren] at hsub'
    exact .gen Q (Formula.closedAt_renameProp f hA₀) hQ hsub'
  | axDBox hA hB =>
    exact .axDBox (Formula.closedAt_renameProp f hA) (Formula.closedAt_renameProp f hB)
  | axDDia hA hB =>
    simpa using IKt2Provable.axDDia (Formula.closedAt_renameProp f hA)
      (Formula.closedAt_renameProp f hB)
  | axDBBox hA hB =>
    exact .axDBBox (Formula.closedAt_renameProp f hA) (Formula.closedAt_renameProp f hB)
  | axDBDia hA hB =>
    simpa using IKt2Provable.axDBDia (Formula.closedAt_renameProp f hA)
      (Formula.closedAt_renameProp f hB)
  | necBox _ ih => exact .necBox (ih f)
  | necBBox _ ih => exact .necBBox (ih f)
  | axAdjBdiaBox hA =>
    simpa using IKt2Provable.axAdjBdiaBox (Formula.closedAt_renameProp f hA)
  | axAdjBoxBdia hA =>
    simpa using IKt2Provable.axAdjBoxBdia (Formula.closedAt_renameProp f hA)
  | axAdjDiaBBox hA =>
    simpa using IKt2Provable.axAdjDiaBBox (Formula.closedAt_renameProp f hA)
  | axAdjBBoxDia hA =>
    simpa using IKt2Provable.axAdjBBoxDia (Formula.closedAt_renameProp f hA)

private theorem core_isClosed {A : Formula} (h : IKt2CoreProvable A) : A.IsClosed := by
  induction h with
  | axK hA hB => exact ⟨hA, ⟨hB, hA⟩⟩
  | axS hA hB hC => exact ⟨⟨hA, ⟨hB, hC⟩⟩, ⟨⟨hA, hB⟩, ⟨hA, hC⟩⟩⟩
  | axFunAll hA hB => exact ⟨⟨hA, hB⟩, ⟨hA, hB⟩⟩
  | axVac hA => exact Formula.isClosed_imp hA (hA.mono (Nat.zero_le 1))
  | axCA hA hC => exact ⟨hA, Formula.isClosed_subst0 hA hC⟩
  | mp _ _ ih1 _ => exact ih1.2
  | gen _ hA _ _ _ => exact hA
  | axDBox hA hB | axDBBox hA hB => exact ⟨⟨hA, hB⟩, ⟨hA, hB⟩⟩
  | necBox _ ih | necBBox _ ih => exact ih
  | axAdjBoxBdia hA => exact ⟨hA, Formula.isClosed_bdia hA⟩
  | axAdjBBoxDia hA => exact ⟨hA, Formula.isClosed_dia hA⟩

private theorem core_swapBox {A : Formula} (h : IKt2CoreProvable A) :
    IKt2CoreProvable A.swapBox := by
  induction h with
  | axK hA hB => exact .axK (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hB)
  | axS hA hB hC =>
    exact .axS (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hB)
      (Formula.closedAt_swapBox hC)
  | axFunAll hA hB =>
    exact .axFunAll (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hB)
  | axVac hA => exact .axVac (Formula.closedAt_swapBox hA)
  | axCA hA hC =>
    rw [Formula.swapBox_imp, Formula.swapBox_all, Formula.swapBox_subst0]
    exact .axCA (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hC)
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | gen P hA hP _ ih =>
    rw [Formula.swapBox_all]
    refine .gen P (Formula.closedAt_swapBox hA) (by simpa using hP) ?_
    simpa [Formula.swapBox_subst0] using ih
  | axDBox hA hB => exact .axDBBox (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hB)
  | axDBBox hA hB => exact .axDBox (Formula.closedAt_swapBox hA) (Formula.closedAt_swapBox hB)
  | necBox _ ih => exact .necBBox ih
  | necBBox _ ih => exact .necBox ih
  | axAdjBoxBdia hA =>
    simpa using IKt2CoreProvable.axAdjBBoxDia (Formula.closedAt_swapBox hA)
  | axAdjBBoxDia hA =>
    simpa using IKt2CoreProvable.axAdjBoxBdia (Formula.closedAt_swapBox hA)

private theorem core_imp_refl {A : Formula} (hA : A.IsClosed) : IKt2CoreProvable (A.imp A) :=
  .mp (.mp (.axS (B := A.imp A) hA (Formula.isClosed_imp hA hA) hA)
    (.axK hA (Formula.isClosed_imp hA hA))) (.axK hA hA)

private theorem core_imp_right {A B C : Formula} (hA : A.IsClosed)
    (h : IKt2CoreProvable (B.imp C)) : IKt2CoreProvable ((A.imp B).imp (A.imp C)) :=
  have ⟨hB, hC⟩ := core_isClosed h
  .mp (.axS hA hB hC) (.mp (.axK (Formula.isClosed_imp hB hC) hA) h)

private theorem core_imp_trans {A B C : Formula}
    (h1 : IKt2CoreProvable (A.imp B)) (h2 : IKt2CoreProvable (B.imp C)) :
    IKt2CoreProvable (A.imp C) :=
  .mp (core_imp_right (core_isClosed h1).1 h2) h1

private theorem core_imp_swap {A B C : Formula}
    (h : IKt2CoreProvable (A.imp (B.imp C))) : IKt2CoreProvable (B.imp (A.imp C)) :=
  have ⟨hA, hB, hC⟩ := core_isClosed h
  core_imp_trans (.axK hB hA) (.mp (.axS hA hB hC) h)

private theorem core_imp_comp {A B C : Formula}
    (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed) :
    IKt2CoreProvable ((B.imp C).imp ((A.imp B).imp (A.imp C))) :=
  core_imp_trans (.axK (Formula.isClosed_imp hB hC) hA) (.axS hA hB hC)

private theorem core_imp_swap_ax {A B C : Formula}
    (hA : A.IsClosed) (hB : B.IsClosed) (hC : C.IsClosed) :
    IKt2CoreProvable ((A.imp (B.imp C)).imp (B.imp (A.imp C))) :=
  core_imp_trans (.axS hA hB hC)
    (.mp (core_imp_swap
      (core_imp_comp hB (Formula.isClosed_imp hA hB) (Formula.isClosed_imp hA hC)))
      (.axK hB hA))

private theorem core_gen_imp {A B : Formula} (P : ℕ) (hA : A.IsClosed)
    (hB : Formula.ClosedAt 1 B) (hPA : P ∉ A.propSyms) (hPB : P ∉ B.propSyms)
    (h : IKt2CoreProvable (A.imp (B.subst0 (Formula.prop P)))) :
    IKt2CoreProvable (A.imp B.all) := by
  have hsubst : (A.imp B).subst0 (Formula.prop P) = A.imp (B.subst0 (Formula.prop P)) := by
    simp [Formula.subst0_closed hA]
  have hgen : IKt2CoreProvable (A.imp B).all :=
    .gen P ⟨hA.mono (Nat.zero_le 1), hB⟩ (by simp [hPA, hPB]) (hsubst ▸ h)
  exact core_imp_trans (.axVac hA) (.mp (.axFunAll (hA.mono (Nat.zero_le 1)) hB) hgen)

private theorem core_all_imp_vac {A B : Formula} (hA : A.IsClosed) (hB : Formula.ClosedAt 1 B) :
    IKt2CoreProvable ((A.imp B).all.imp (A.imp B.all)) :=
  core_imp_swap (core_imp_trans (.axVac hA)
    (core_imp_swap (.axFunAll (hA.mono (Nat.zero_le 1)) hB)))

private theorem core_axAdjDiaBBox {A : Formula} (hA : A.IsClosed) :
    IKt2CoreProvable (A.bbox.dia.imp A) := by
  let body := Formula.imp (Formula.box
    (Formula.imp (A.bbox.shift 1 0) (Formula.bbox (Formula.bvar 0)))) (Formula.bvar 0)
  have hbody : Formula.ClosedAt 1 body :=
    ⟨⟨Formula.closedAt_shift (d := 1) (c := 0) hA, Nat.zero_lt_succ 0⟩, Nat.zero_lt_succ 0⟩
  have hsubst : body.subst0 A = .imp (.box (.imp A.bbox A.bbox)) A := by
    simp [body, Formula.subst0_shift1]
  have hboxBB : (A.bbox.imp A.bbox).box.IsClosed :=
    Formula.isClosed_box
      (Formula.isClosed_imp (Formula.isClosed_bbox hA) (Formula.isClosed_bbox hA))
  have heval := IKt2CoreProvable.mp
    (core_imp_swap (core_imp_refl (Formula.isClosed_imp hboxBB hA)))
    (.necBox (core_imp_refl (Formula.isClosed_bbox hA)))
  exact core_imp_trans (hsubst ▸ .axCA hbody hA) heval

private theorem core_axDDia {A B : Formula} (hA : A.IsClosed) (hB : B.IsClosed) :
    IKt2CoreProvable ((A.imp B).box.imp (A.dia.imp B.dia)) := by
  let P := Formula.freshNat (A.propSyms ∪ B.propSyms)
  have hPA : P ∉ A.propSyms := fun hm => Formula.freshNat_not_mem _ (Finset.mem_union_left _ hm)
  have hPB : P ∉ B.propSyms := fun hm => Formula.freshNat_not_mem _ (Finset.mem_union_right _ hm)
  have hP : (Formula.prop P).IsClosed := trivial
  have hBP : (B.imp (Formula.prop P).bbox).IsClosed := Formula.isClosed_imp hB hP
  have hAP : (A.imp (Formula.prop P).bbox).IsClosed := Formula.isClosed_imp hA hP
  have hAB : (A.imp B).IsClosed := Formula.isClosed_imp hA hB
  have hcomp : IKt2CoreProvable
      ((A.imp B).imp ((B.imp (Formula.prop P).bbox).imp (A.imp (Formula.prop P).bbox))) :=
    core_imp_swap (core_imp_comp hA hB hP)
  have h1 : IKt2CoreProvable ((A.imp B).box.imp
      ((B.imp (Formula.prop P).bbox).box.imp (A.imp (Formula.prop P).bbox).box)) :=
    core_imp_trans (.mp (.axDBox hAB (Formula.isClosed_imp hBP hAP)) (.necBox hcomp))
      (.axDBox hBP hAP)
  let bodyA := Formula.imp (Formula.box
    (Formula.imp (A.shift 1 0) (Formula.bbox (Formula.bvar 0)))) (Formula.bvar 0)
  have hbodyA : Formula.ClosedAt 1 bodyA :=
    ⟨⟨Formula.closedAt_shift (d := 1) (c := 0) hA, Nat.zero_lt_succ 0⟩, Nat.zero_lt_succ 0⟩
  have hsubstA : bodyA.subst0 (.prop P) = .imp (.box (.imp A (.bbox (.prop P)))) (.prop P) := by
    simp [bodyA, Formula.subst0_shift1]
  have h2 : IKt2CoreProvable ((A.imp (Formula.prop P).bbox).box.imp (A.dia.imp (.prop P))) :=
    core_imp_swap (hsubstA ▸ .axCA hbodyA hP)
  have h3 : IKt2CoreProvable ((A.imp B).box.imp
      (A.dia.imp ((B.imp (Formula.prop P).bbox).box.imp (.prop P)))) :=
    core_imp_trans (core_imp_trans h1 (core_imp_right (Formula.isClosed_box hBP) h2))
      (core_imp_swap_ax (Formula.isClosed_box hBP) (Formula.isClosed_dia hA) hP)
  let bodyB := Formula.imp (Formula.box
    (Formula.imp (B.shift 1 0) (Formula.bbox (Formula.bvar 0)))) (Formula.bvar 0)
  have hbodyB : Formula.ClosedAt 1 bodyB :=
    ⟨⟨Formula.closedAt_shift (d := 1) (c := 0) hB, Nat.zero_lt_succ 0⟩, Nat.zero_lt_succ 0⟩
  let absBody := Formula.imp A.dia bodyB
  have habs : Formula.ClosedAt 1 absBody :=
    ⟨(Formula.isClosed_dia hA).mono (Nat.zero_le 1), hbodyB⟩
  have hsubstB : absBody.subst0 (.prop P) =
      A.dia.imp ((B.imp (Formula.prop P).bbox).box.imp (.prop P)) := by
    simp [absBody, bodyB, Formula.subst0_shift1, Formula.subst0_closed (Formula.isClosed_dia hA)]
  have hgen : IKt2CoreProvable ((A.imp B).box.imp absBody.all) :=
    core_gen_imp P hAB habs (by simp [hPA, hPB])
      (by simp [absBody, bodyB, hPA, hPB]) (hsubstB ▸ h3)
  exact core_imp_trans hgen (core_all_imp_vac (Formula.isClosed_dia hA) hbodyB)

/-- Equivalence of the minimal core axiomatisation and the full `IKt2` axiomatisation. -/
theorem ikt2Core_iff_ikt2 {A : Formula} : IKt2CoreProvable A ↔ IKt2Provable A := by
  constructor
  · intro h
    induction h with
    | axK hA hB => exact .axK hA hB
    | axS hA hB hC => exact .axS hA hB hC
    | axFunAll hA hB => exact .axFunAll hA hB
    | axVac hA => exact .axVac hA
    | axCA hA hC => exact .axCA hA hC
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2
    | gen P hA hP _ ih => exact .gen P hA hP ih
    | axDBox hA hB => exact .axDBox hA hB
    | axDBBox hA hB => exact .axDBBox hA hB
    | necBox _ ih => exact .necBox ih
    | necBBox _ ih => exact .necBBox ih
    | axAdjBoxBdia hA => exact .axAdjBoxBdia hA
    | axAdjBBoxDia hA => exact .axAdjBBoxDia hA
  · intro h
    induction h with
    | axK hA hB => exact .axK hA hB
    | axS hA hB hC => exact .axS hA hB hC
    | axFunAll hA hB => exact .axFunAll hA hB
    | axVac hA => exact .axVac hA
    | axCA hA hC => exact .axCA hA hC
    | mp _ _ ih1 ih2 => exact .mp ih1 ih2
    | gen P hA hP _ ih => exact .gen P hA hP ih
    | axDBox hA hB => exact .axDBox hA hB
    | axDDia hA hB => exact core_axDDia hA hB
    | axDBBox hA hB => exact .axDBBox hA hB
    | axDBDia hA hB =>
      simpa using core_swapBox (core_axDDia (Formula.closedAt_swapBox hA)
        (Formula.closedAt_swapBox hB))
    | necBox _ ih => exact .necBox ih
    | necBBox _ ih => exact .necBBox ih
    | axAdjBdiaBox hA =>
      simpa using core_swapBox (core_axAdjDiaBBox (Formula.closedAt_swapBox hA))
    | axAdjBoxBdia hA => exact .axAdjBoxBdia hA
    | axAdjDiaBBox hA => exact core_axAdjDiaBBox hA
    | axAdjBBoxDia hA => exact .axAdjBBoxDia hA

end

end Papers.arxiv_2602_06253
